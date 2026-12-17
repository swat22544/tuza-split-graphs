#!/usr/bin/env bash
# Run in Lean/ and supply a new log directory. Mathlib must be available.
set -euo pipefail
[[ $# -eq 1 && -f Main.lean ]]
mkdir -- "$1"
d=$(cd -- "$1" && pwd -P)
export LEAN_NUM_THREADS=5
lake env lean --version | tee "$d/version.log"
sha256sum *.lean lakefile.toml lake-manifest.json lean-toolchain > "$d/inputs.sha256"
lake --no-cache build Main > "$d/build.log" 2>&1 || { tail -40 "$d/build.log"; exit 1; }
lake env leanchecker --fresh -v Main > "$d/fresh.log" 2>&1 &
fresh=$!
lake env lean Audit.lean > "$d/signatures.log" 2>&1 || { grep 'error' "$d/signatures.log" | head;exit 1; }
python3 -IB verify.py "$d/signatures.log" > "$d/axioms.tsv"
lake env leanchecker -v Konig SplitResidual HalfCut ResidualGraph Movable Blocks MergePairs BalancedCut Uniform AuditCore Metrics BoundK SharpArithmetic OwnerFive PairFive SaveFive SharpBudget BadFive Redundant TreeOwner SaveFull Peak FourTight HostMetric MainFive BiasedCut Exposure FairSigns FirstPower GroupSums HallSurplus Heavy Imbalance LockPower NeighbourScore PowerAverage PowerBridge PowerCalc PowerDensity PowerMain Protected ResidualCount ResidualDensity ResidualExact ResidualMetric ResidualQuarter RootThree Main > "$d/checker.log" 2>&1
test "$(grep -c '^replaying ' "$d/checker.log")" = 48
sha256sum --check "$d/inputs.sha256" >/dev/null
echo 'PASS 48 named modules' | tee "$d/status.log"
wait "$fresh"
sha256sum --check "$d/inputs.sha256" >/dev/null
echo 'PASS fresh replay of Main including imports' | tee -a "$d/status.log"
