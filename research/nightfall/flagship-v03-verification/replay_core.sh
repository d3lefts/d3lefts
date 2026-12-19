#!/usr/bin/env bash
set -euo pipefail
ML=$(cd "${1:?Usage: replay_core.sh /path/to/mathlib}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$ML" rev-parse HEAD)" = b19a33db3379b26e9dd8e640ee93c4f0548fca0a
lean --version | grep -F 'version 4.37.0'
export LEAN_PATH="$(cd "$ML" && lake env printenv LEAN_PATH)"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC/FiniteClassification.lean" "$BUILD/"
cd "$BUILD"
lean -o FiniteClassification.olean FiniteClassification.lean | tee audit.log
python3 - <<'PY'
from pathlib import Path
import re
p=Path('audit.log').read_text()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",p)
assert len(rows)+p.count('does not depend on any axioms')==8
assert all(set(x.strip() for x in row.split(',')) <= {'propext','Classical.choice','Quot.sound'} for row in rows)
s=Path('FiniteClassification.lean').read_text()
old='(∃ x, P (sig x)) ↔ ∃ σ ∈ realized, P σ := by'
assert s.count(old)==1
Path('MutatedFiniteClassification.lean').write_text(s.replace(old,'(∃ x, P (sig x)) ↔ ∃ σ ∈ realized, ¬P σ := by'))
PY
if lean MutatedFiniteClassification.lean > negative.log 2>&1; then
  echo 'FAIL: false witness statement accepted'; exit 1
fi
grep -m 1 'error' negative.log
echo 'PASS: fresh core proof, standard-axiom audit, changed witness rejected.'
