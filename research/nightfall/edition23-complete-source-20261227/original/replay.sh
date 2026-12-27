#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
mode=core
if (( $# > 0 ));then mode=$1;fi
if [[ -f SHA256SUMS ]];then sha256sum --check --quiet SHA256SUMS; echo 'PASS archive manifest';fi
if [[ $mode == manifest ]];then exit 0;fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
D="$PWD"
mkdir -p "$T/calculations" "$T/tables" "$T/checks"
cp -R checks/*.py "$T/checks/"
cp -R calculations/library "$T/calculations/"
checklog(){
  local name="$1"; shift
  "$@" > "$T/result"
  diff -u "$D/logs/$name" "$T/result"
  printf 'PASS %s\n' "$name"
}
if [[ $mode == core || $mode == all ]];then
  (cd "$T"
   for p in grid menu verify crosscheck check_menu transition test_transition; do
      checklog "$p.txt" python3 "calculations/library/$p.py"
   done
   for p in profile arity;do checklog "$p.txt" python3 "checks/$p.py";done
   checklog certs.txt python3 checks/certificates.py
   for f in tables/* calculations/library/tables/*;do cmp "$D/$f" "$f";done)
  (cd H; sha256sum --check --quiet MANIFEST.sha256
   node checker.js > "$T/receipt.json"; cmp "$T/receipt.json" receipt.json
   python3 verify.py > "$T/independent.json"; cmp "$T/independent.json" independent.json
   echo 'PASS arithmetic checks and source archive')
fi
if [[ $mode == intervention || $mode == all ]];then
 (cd calculations/NIGHTFALL_20
  for p in verify negative second stability;do
   log="$p"; if [[ "$p" = verify ]];then log=price;fi
   checklog "legacy_$log.txt" python3 "check/$p.py"
  done
  python3 check/table.py "$T/price"
  for f in purchases.csv separating_sets.csv;do cmp "evidence/$f" "$T/price/$f";done)
fi
if [[ $mode == boundary || $mode == all ]];then
  checklog comparison.log python3 comparison/evidence/replay.py
  checklog small.log python3 boundary/small.py
  checklog decisions.log python3 boundary/decisions.py
  checklog star.log python3 boundary/star.py
  g++ -std=c++17 -O3 boundary/enumerate.cpp -o "$T/enum"
  g++ -std=c++17 -O3 boundary/recount.cpp -o "$T/other"
  "$T/enum" < boundary/d2.in > "$T/totals" 2> "$T/A"
  diff -u logs/enumerate.log "$T/totals"
  "$T/other" < boundary/d2.in > "$T/B"
  checklog check.log python3 boundary/check.py "$T/A" "$T/B"
  echo "PASS 16420 tables, two enumerations and disjoint-trace tests"
fi
if [[ $mode == note || $mode == paper || $mode == all ]];then
  mkdir -p build
  (cd manuscript; python3 extract.py
   for p in 1 2; do pdflatex -interaction=nonstopmode -halt-on-error Note.tex >note.log || { tail -35 note.log;exit 1; }; done
   if grep -E 'Overfull|Missing character|undefined references|does not exist' note.log;then exit 1;fi
   cp Note.pdf ../build/NIGHTFALL_The_Cost_of_One_More_Erasure_23.pdf)
  python3 checks/note.py
fi
if [[ $mode == formal || $mode == all ]];then
  checklog lean.log lean lean/Distinction.lean
  checklog Boundary.log lean lean/Boundary.lean
  checklog capacity.log lean lean/Capacity.lean
  checklog legacy_Price.lean.log lean calculations/NIGHTFALL_20/check/Price.lean
fi
if [[ $mode == lab || $mode == all ]];then
  checklog lab.txt python3 checks/lab_test.py
fi
if [[ $mode == paper || $mode == all ]];then
  (cd manuscript;python3 cover.py
   for p in 1 2;do pdflatex -interaction=nonstopmode -halt-on-error Main.tex >pass.log || { tail -35 pass.log;exit 1; };done
   if grep -E 'Overfull|Missing character|undefined references' pass.log;then exit 1;fi)
  python3 reader.py
  python3 checks/reader_test.py
fi
case "$mode" in core|boundary|note|intervention|formal|lab|paper|all) ;; *) echo 'Choose manifest, core, boundary, note, intervention, formal, lab, paper or all';exit 2;; esac

