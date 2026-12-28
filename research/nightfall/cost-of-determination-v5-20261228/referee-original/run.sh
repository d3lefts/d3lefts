#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 0 && $# -ne 3 ]]; then
    echo 'Usage: bash run.sh [rebuilt-v5-directory saved-v5.pdf saved-v4.pdf]' >&2
    exit 2
fi
folder=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
(cd "$folder" && sha256sum --check --quiet SHA256SUMS)
compare_log() {
    local name=$1
    shift
    "$@" > "$work/$name.log"
    diff -u "$folder/$name.log" "$work/$name.log"
    echo "PASS $name"
}
for check in layers rank derivations construction; do
    compare_log "$check" python3 "$folder/$check.py"
done
g++ -std=c++17 -Wall -Wextra -O3 "$folder/overlaps.cpp" -o "$work/overlaps"
compare_log overlaps "$work/overlaps"
if [[ $# -eq 3 ]]; then
    compare_log pages python3 "$folder/pages.py" "$@"
else
    echo 'Optional document comparison skipped. Supply all three paths to run it.'
fi
