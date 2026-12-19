#!/usr/bin/env bash
set -euo pipefail
ABC=$(cd "${1:?Usage: replay_external.sh /path/to/abc-lean}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$ABC" rev-parse HEAD)" = 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
lean --version | grep -F 'version 4.36.0'
cd "$ABC"
lake exe cache get Mathlib
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake build Theorems.Riemann New.Corollaries.PowerSum.LowerBound New.WittVanishing.Range Lib.Height.Combination
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC"/FiniteClassification.lean "$SRC"/ArithmeticHeightBridge.lean "$SRC"/RHClosure.lean "$BUILD"/
cp "$SRC"/dot/lean/*.lean "$BUILD"/
cd "$BUILD"
export LEAN_PATH="$BUILD:$LEAN_PATH"
# Current Dot sources were written on 4.37. A port failure is not a pass.
for f in FiniteClassification ArithmeticHeightBridge ShiftedSeries ShiftedTail LocalResidue LogDerivTail ActualResidue PrimeDerivative PrimePowerExpansion MobiusCancellation SourceIdentity ShiftedResidue ResidueClassification LocalLogModel ShiftedLocalLift FinalLocal RHClosure; do
  echo "Checking $f"
  lean -o "$f.olean" "$f.lean" | tee "$f.audit.log"
  if grep -q 'sorryAx\|declaration uses.*sorry' "$f.audit.log"; then exit 1; fi
done
python3 - <<'PY'
from pathlib import Path
import re
for f, names in {
  "ArithmeticHeightBridge": ["torsion_matrix_height_zero","grouped_height_bound","grouped_non_cancellation"],
  "RHClosure": ["Theorems.riemannHypothesis","shiftedPrimeSeries_local_lift_iff_not_squarefree"]
}.items():
  s=Path(f+".audit.log").read_text()
  for n in names:
    matches=re.findall(r"'([^']*"+re.escape(n)+r")' depends on axioms: \[([^\]]*)\]",s)
    assert len(matches)==1,(f,n)
    assert set(x.strip() for x in matches[0][1].split(','))<= {'propext','Classical.choice','Quot.sound'},matches
print("PASS: actual imported external closure endpoints, standard axioms only")
PY
