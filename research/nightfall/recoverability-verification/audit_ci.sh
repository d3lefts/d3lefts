#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
lake build Nightfall:elabArts
lake env lean Audit.lean | tee axioms.log
python3 - <<'PY'
from pathlib import Path
import re
s=Path('axioms.log').read_text()
expected=set(re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M))
found={}
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.S):
    assert m[1] not in found
    found[m[1]]={a.strip() for a in (m[3] or '').split(',') if a.strip()}
assert expected==set(found),(expected-set(found),set(found)-expected)
assert all(v<={'propext','Classical.choice','Quot.sound'} for v in found.values()),found
print(f'PASS: {len(found)} theorem axiom audits')
PY
cat > Negative.lean <<'LEAN'
import Nightfall
open Nightfall.Recoverability
example : ∀ n : ℕ, 0 < n → ¬ Function.Injective
    (scalarObservation (fun (_ : Fin 1) => (1 : ℚ)) n) := by
  rw [persistent_scalar_iff]
  simp
LEAN
if lake env lean Negative.lean > negative.log 2>&1; then
  echo 'FAIL: false theorem accepted'; exit 1
fi
cat negative.log
grep -F '⊢ False' negative.log
echo 'PASS: negative control rejected'
python3 check_admissibility.py --emit-lean KernelExamples.lean
lake env lean KernelExamples.lean
echo "PASS: 800 generated Lean reconstruction certificates and one negative control"

lake env lean DirectionExamples.lean
echo "PASS: three executable Lean direction controls"

lake env lean CatalogueExamples.lean
echo "PASS: three executable catalogue controls (yes/no/invalid)"
