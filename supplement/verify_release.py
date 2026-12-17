"""Check the release inventory and recorded outputs without a Lean install.
Run from the unpacked archive with python3 -IB verify_release.py.
This does not check the mathematical proofs. Follow README.md for replay.
"""
from hashlib import sha256
from pathlib import Path, PurePosixPath
from subprocess import check_output
from sys import executable

root = Path(__file__).resolve().parent
e = root / 'Evidence'


def inventory(path, base):
    names = set()
    for entry in path.read_text(encoding="utf-8").splitlines():
        digest, item = entry.split('  ', 1)
        rel = PurePosixPath(item)
        if rel.is_absolute() or '..' in rel.parts or item in names:
            raise SystemExit('Unexpected inventory entry '+item)
        f = (base / rel).resolve()
        if base not in f.parents or sha256(f.read_bytes()).hexdigest() != digest:
            raise SystemExit('Hash mismatch '+item)
        names.add(item)
    print('Verified',len(names),'entries in',path.relative_to(root))
    return names


def compare(out, cwd, *args):
    data = check_output([executable,'-X','utf8','-IB',*args],cwd=cwd)
    if data.decode('utf8').splitlines() != (e / out).read_text(encoding='utf8').splitlines():
        raise SystemExit('Output mismatch '+out)
    print('Reproduced',out)


if __name__ == '__main__':
    inventory(root / 'SHA256SUMS',root)
    inp = inventory(e / 'inputs.sha256',root / 'Lean')
    if len(inp) != 52:
        raise SystemExit('Unexpected input count')
    compare('axioms.tsv',root/'Lean','verify.py',str(e/'signatures.log'))
    compare('comparison.txt',root,'comparison.py')
    compare('example.json',root,'criteria.py','32768','67129344','--k','184539138','--S','26933807194112')
    compare('small-checks.txt',root,'check.py')
    print('PASS archive and recorded outputs. See README.md for separate Lean replay.')
