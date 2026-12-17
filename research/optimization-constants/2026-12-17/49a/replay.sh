#!/bin/sh
# One-command replay for the 49a lower bound 1.571635112267 (see README.md).
# Needs python3 (stdlib only) and a C compiler; set LEAN=1 to also build the Lean proof
# (Lean 4.36.0 via elan; downloads Mathlib, slow without `lake exe cache get`).
set -e
cd "$(dirname "$0")"
echo "== 1. checksums"; sha256sum -c --quiet SHA256SUMS.txt && echo "all files match SHA256SUMS.txt"
echo "== 2. Du's pinned automaton re-extracted from his Data.lean"
T=$(mktemp -d)
python3 -I inputs/parse_du.py inputs/du-Data.lean $T/du.json >/dev/null
python3 -I inputs/tojson_txt.py $T/du.json $T/du.txt
cmp $T/du.txt inputs/du-automaton.txt && echo "inputs/du-automaton.txt matches Du's Data.lean"
echo "== 3. provenance (what is inherited from Du)"; python3 -I checkers/provenance.py inputs/du-automaton.txt witness/automaton.txt | tail -3
echo "== 4. independent Python checker (binary tries)"
python3 -I checkers/check2.py witness/automaton.txt > $T/c2.log; grep "^violations" $T/c2.log
grep -q "^violations: 0$" $T/c2.log
echo "== 5. C checker (ternary lookup tables)"
cc -O2 -o $T/aut checkers/aut.c -lm
$T/aut check witness/automaton.txt | tail -1 | tee $T/aut.log; grep -q "^violations 0 " $T/aut.log
echo "== 6. exact integer rate certificate"
python3 -I checkers/check_cert.py witness/automaton.txt witness/certificate.json
echo "== 7. Lean data file regenerated from the witness"
python3 -I checkers/gen_lean.py witness/automaton.txt witness/certificate.json > $T/Data.lean
cmp $T/Data.lean lean/C49a/Data.lean && echo "lean/C49a/Data.lean is exactly the witness + certificate"
echo "== 8. negative controls (each must be rejected by both checkers)"
for f in negative-controls/T*.txt; do
  a=$($T/aut check $f | tail -1 | awk '{print $2}')
  if python3 -I checkers/check2.py $f > $T/n.log 2>&1; then echo "NOT REJECTED by check2: $f"; exit 1; fi
  [ "$a" != "0" ] || { echo "NOT REJECTED by aut: $f"; exit 1; }
  echo "rejected: $(basename $f)  (aut violations $a, check2 exit 1)"
done
python3 -I - <<'PY'
import json; d = json.load(open("witness/certificate.json")); d["bound_num"] += 1
json.dump(d, open("/tmp/_49a_badcert.json", "w"))
PY
if python3 -I checkers/check_cert.py witness/automaton.txt /tmp/_49a_badcert.json >/dev/null; then echo "bound+1e-12 NOT rejected"; exit 1; fi
echo "rejected: certificate with bound raised by 1e-12"
if [ "${LEAN:-0}" = 1 ]; then
  echo "== 9. Lean build (kernel-checked proof)"
  (cd lean && (lake exe cache get || true) && lake build && lake env lean AxiomAudit.lean)
fi
rm -rf $T
echo "REPLAY OK: C_49a > 1571635112267/10^12 = 1.571635112267"
