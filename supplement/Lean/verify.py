from pathlib import Path
import re,sys
expected=re.findall(r'^#print axioms (\S+)$',Path("Audit.lean").read_text(),re.M)
t=Path(sys.argv[1]).read_text(encoding='utf8')
got=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",t)
if len(set(expected))!=len(expected) or [k for k,v in got]!=expected:raise SystemExit('inventory mismatch')
print('declaration\tdependencies')
for k,v in got:
    a=[x.strip() for x in v.split(',')]
    if not set(a)<={'propext','Classical.choice','Quot.sound'}:raise SystemExit(k)
    print(k+'\t'+', '.join(a))
