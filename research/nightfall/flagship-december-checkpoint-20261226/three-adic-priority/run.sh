#!/usr/bin/env bash
# Run in an extracted archive. Only temporary files are written.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
sha256sum --quiet --check SHA256SUMS
echo "PASS SHA256SUMS"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
if [ "$#" -eq 0 ]; then set -- audit; fi
for mode; do
case "$mode" in
audit)
    for tag in phase phase_alt; do
        def=()
        if [ "$tag" = phase_alt ]; then def=(-DSECOND); fi
        g++ -O3 -std=c++17 -Wall -Wextra -pedantic "${def[@]}" checks/phase.cpp -o "$d/$tag"
        "$d/$tag" > "$d/$tag.log"
        diff -u "evidence/$tag.log" "$d/$tag.log"
        head -1 "$d/$tag.log"
        tail -1 "$d/$tag.log"
    done
    for tag in witness rates; do
        python3 "checks/$tag.py" > "$d/$tag.log"
        diff -u "evidence/$tag.log" "$d/$tag.log"
        cat "$d/$tag.log"
    done
    ;;
paper)
    mkdir -p "$d/paper"
    cp report/*.tex "$d/paper/"
    (cd "$d/paper"
     for round in 1 2; do
         pdflatex -halt-on-error -interaction=nonstopmode Priority.tex > build.log || { tail -30 build.log; exit 1; }
     done
     if grep -E 'Overfull|undefined references|multiply defined|does not exist' build.log; then exit 1; fi
     grep -F '11 pages' build.log)
    if cmp -s "$d/paper/Priority.pdf" NIGHTFALL_3adic_Priority.pdf; then
        echo "PASS review PDF is byte-identical"
    else
        echo "Rebuilt PDF differs in bytes. Check fonts and TeX versions."
    fi
    ;;
original|lean)
    unzip -qo baseline/NIGHTFALL_3adic_Composition_Source.zip -d "$d/source"
    if [ "$mode" = original ]; then
        bash "$d/source/NIGHTFALL_3adic_Composition/replay.sh" core
    else
        bash "$d/source/NIGHTFALL_3adic_Composition/replay.sh" lean paper
    fi
    ;;
*) echo "Available modes are audit, paper, original, lean" >&2; exit 2;;
esac
done
