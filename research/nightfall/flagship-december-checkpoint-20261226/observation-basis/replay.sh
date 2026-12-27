#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
sha256sum --quiet -c SHA256SUMS
echo 'PASS manifest'
if [ "$#" -eq 0 ]; then set -- quick; fi
if [ "$1" = all ]; then set -- quick lean paper; fi
for mode in "$@"; do
 case "$mode" in
 quick)
   for key in finite square estimates proofs; do
     python3 "check_$key.py" > "$w/actual"
     cat "$w/actual"
     diff -u "evidence/$key.log" "$w/actual"
   done
   ;;
 lean)
   lean --version
   lean Observation.lean > "$w/leanlog" || { cat "$w/leanlog"; exit 1; }
   cat "$w/leanlog"
   diff -u evidence/Lean.log "$w/leanlog"
   ;;
 paper)
   cp proof/*.tex "$w/"
   (cd "$w"
    for round in 1 2; do
      pdflatex -halt-on-error -interaction=nonstopmode Observation.tex > run.log || { tail -24 run.log; exit 1; }
    done
    if grep -E 'Overfull|undefined references|multiply defined|does not exist' Observation.log; then exit 1; fi
    grep 'Output written on' Observation.log)
   if cmp -s "$w/Observation.pdf" NIGHTFALL_Observation_Basis.pdf; then
     echo 'PASS rebuilt PDF is byte-identical'
   else
     echo 'PDF rebuilt with different bytes. Compare local tool and font versions.'
   fi
   if [ -n "${PAPER_TO:-}" ]; then
      test ! -e "${PAPER_TO:-}"
      cp "$w/Observation.pdf" "${PAPER_TO:-}"
   fi
   ;;
 *) echo 'Choose quick, lean, paper or all.'; exit 2;;
 esac
done
