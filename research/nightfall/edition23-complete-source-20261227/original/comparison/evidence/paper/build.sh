#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 1 2
do
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=NIGHTFALL_Priority_Audit_22 Audit.tex > build.log || { tail -25 build.log; exit 1; }
done
grep -E "Overfull|Warning|Output written|ROC-PAGE" build.log || :
