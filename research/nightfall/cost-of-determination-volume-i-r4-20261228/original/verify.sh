#!/usr/bin/env bash
# Recompute the finite checks and compare each with its retained output.
#   bash verify.sh                      every stage
#   bash verify.sh proofs boundary      selected stages, from
#                                       proofs catalogue intervention boundary field extensions exact polynomials
# CHECK_UB=1 repeats the permutation and exact C++ checks under the undefined-behavior sanitizer.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
V="$PWD/verify"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

same(){                                   # same EXPECTED LABEL COMMAND...
  local want=$1 label=$2; shift 2
  "$@" > "$T/out"
  diff -u "$want" "$T/out"
  echo "PASS $label"
}

proofs(){
  cd "$V/checks"
  local f
  for f in decisions incidence windows ratios families private increases memory fock calls transfer shear noise models audit clock_check clock/conditioning; do
    same "$f.log" "checks/$f" python3 "$f.py"
  done
  g++ -std=c++17 -O3 -Wall -Wextra shuffle.cpp -o "$T/shuffle"
  same shuffle.log checks/shuffle "$T/shuffle"
  if [[ ${CHECK_UB:-0} == 1 ]]; then
    g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all shuffle.cpp -o "$T/sanitized"
    same shuffle.log 'checks/shuffle (sanitized)' "$T/sanitized"
  fi
}

catalogue(){
  local G="$V/grid" p f
  mkdir -p "$T/calculations" "$T/tables" "$T/checks"
  cp "$G"/checks/*.py "$T/checks/"
  cp -R "$G/calculations/library" "$T/calculations/"
  cd "$T"                                 # these programs write their tables
  for p in grid menu verify crosscheck check_menu transition test_transition; do
    same "$G/logs/$p.txt" "catalogue/$p" python3 "calculations/library/$p.py"
  done
  for p in profile arity; do same "$G/logs/$p.txt" "catalogue/$p" python3 "checks/$p.py"; done
  same "$G/logs/certs.txt" catalogue/certificates python3 checks/certificates.py
  for f in tables/* calculations/library/tables/*; do cmp "$G/$f" "$f"; done
  cd "$G/H"
  same receipt.json catalogue/arithmetic node checker.js
  same independent.json 'catalogue/arithmetic (second program)' python3 verify.py
}

intervention(){
  cd "$V/grid/calculations/NIGHTFALL_20"
  local p f
  for p in price:verify negative:negative second:second stability:stability; do
    same "$V/grid/logs/legacy_${p%%:*}.txt" "intervention/${p%%:*}" python3 "check/${p##*:}.py"
  done
  python3 check/table.py "$T/price"
  for f in purchases.csv separating_sets.csv; do cmp "evidence/$f" "$T/price/$f"; done
}

boundary(){
  cd "$V/grid"
  local f
  for f in profiles calibration reverse tier; do
    same "comparison/evidence/logs/$f.log" "boundary/$f" python3 -I "comparison/evidence/checks/$f.py"
  done
  for f in small decisions star; do same "logs/$f.log" "boundary/$f" python3 "boundary/$f.py"; done
  g++ -std=c++17 -O3 boundary/enumerate.cpp -o "$T/enumerate"
  g++ -std=c++17 -O3 boundary/recount.cpp -o "$T/recount"
  "$T/enumerate" < boundary/d2.in > "$T/totals" 2> "$T/A"
  diff -u logs/enumerate.log "$T/totals"
  "$T/recount" < boundary/d2.in > "$T/B"
  same logs/check.log 'boundary/two enumerations of 16420 tables' python3 boundary/check.py "$T/A" "$T/B"
}

field(){
  cd "$V/field"
  local f
  for f in *.py curvature/*.py; do python3 "$f"; echo "PASS field/$f"; done > "$T/field"
  diff -u replay.log "$T/field"
  echo 'PASS 22 field and geometry programs'
}

extensions(){
  cd "$V/extensions"
  local g="$V/grid/boundary" name
  for name in layers brackets audit six; do same "$name.log" "extensions/$name" python3 "$name.py"; done
  for name in growing-demand-envelope coverage-rank-bundling; do
     same "$name.log" "extensions/$name" node "$name.js"
  done
  g++ -std=c++17 -O3 -Wall -Wextra shuffle_counts.cpp -o "$T/second_walks"
  same shuffle_counts.log extensions/second_walks "$T/second_walks"
  if [[ ! -e "$T/A" ]]; then
    g++ -std=c++17 -O3 "$g/enumerate.cpp" -o "$T/anchors"
    "$T/anchors" <"$g/d2.in" >"$T/totals" 2>"$T/A"
    diff -u "$V/grid/logs/enumerate.log" "$T/totals"
  fi
  python3 validate.py "$T/A" "$g/d2.in"
  python3 test_pack.py "$V/.." "$T/A" "$T/matchings.csv"
  cmp "$T/matchings.csv" matchings.csv
  echo 'PASS regenerated all matching certificates'
  if [[ -v ABC_LEAN_SOURCE ]]; then
    same upstream.log 'arithmetic source blobs and declarations (static only)' python3 upstream.py "$ABC_LEAN_SOURCE"
  fi
}

exact(){
  cd "$V/exact"
  local n
  for n in layers construction scope rank derivations; do
    same "$n.log" "exact/$n" python3 "$n.py"
  done
  for n in overlaps equality; do
    g++ -std=c++17 -Wall -Wextra -O3 "$n.cpp" -o "$T/$n"
    same "$n.log" "exact/$n" "$T/$n"
    if [[ ${CHECK_UB:-0} == 1 ]]; then
      g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all "$n.cpp" -o "$T/$n-sanitized"
      same "$n.log" "exact/$n (sanitized)" "$T/$n-sanitized"
    fi
  done
  same volume.log exact/volume python3 volume.py
}

polynomials(){ bash "$V/edits/verify.sh" full; }

all=(proofs catalogue intervention boundary field extensions exact polynomials)
stages=("$@")
(( $# )) || stages=("${all[@]}")
for s in "${stages[@]}"; do
  [[ " ${all[*]} " == *" $s "* ]] || { echo "Unknown stage: $s. Choose from ${all[*]}" >&2; exit 2; }
done
sha256sum --check --quiet SHA256SUMS
echo 'PASS source integrity'
python3 compare.py
echo 'PASS manuscript comparison'
for p in examples prices discount radius chain mutants chain_absolute edits controls probes; do
  same "research/$p.log" "research/$p" python3 "research/$p.py"
done
for s in "${stages[@]}"; do ( "$s" ); done
if (( $# )); then echo "PASS ${stages[*]}"; else echo 'PASS full verification suite'; fi
