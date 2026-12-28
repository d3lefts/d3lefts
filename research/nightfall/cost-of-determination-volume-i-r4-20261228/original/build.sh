#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
out="$PWD/NIGHTFALL_The_Cost_of_Determination_Volume_I_R4.pdf"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp paper/*.tex "$T/"
python3 -B "$ROOT/evidence_kit.py" "$T"
(
    cd "$T"
    for pass in 1 2 3 4; do
        if test "$pass" = 3; then
            python3 -B "$ROOT/index_pages.py" main.aux subject.tex
        fi
        pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex > pass.log || {
            tail -40 pass.log
            exit 1
        }
    done
    if grep -E 'LaTeX Warning:|Package .* Warning:|There were undefined|multiply defined|Missing character|^Overfull |pdfTeX warning' main.log; then
        echo "Check the TeX log for warnings." >&2
        exit 1
    fi
    python3 -B "$ROOT/index_pages.py" main.aux index-check.tex
    cmp index-check.tex subject.tex
    grep 'Output written on' pass.log
    cp main.pdf "$out"
)
echo "Built $out"

