#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
out="$PWD/NIGHTFALL_The_Cost_of_Determination_Compact.pdf"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp paper/*.tex "$T/"
(
    cd "$T"
    for pass in 1 2 3; do
        pdflatex -interaction=nonstopmode -halt-on-error -file-line-error main.tex > pass.log || {
            tail -40 pass.log
            exit 1
        }
    done
    if grep -E 'LaTeX Warning:|Package .* Warning:|There were undefined|multiply defined|Missing character|^Overfull |pdfTeX warning' main.log; then
        echo "Check the TeX log for warnings." >&2
        exit 1
    fi
    grep 'Output written on' pass.log
    cp main.pdf "$out"
)
echo "Built $out"

