#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ -f SHA256SUMS ]];then sha256sum --quiet -c SHA256SUMS;fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp ./*.py "$T/"
mode=${1:-quick}
case "$mode" in
  quick|full) ;;
  *) echo 'Usage: bash verify.sh [quick|full]' >&2;exit 2;;
esac
for task in discount radius restrictions blocks diagonals;do
 python3 -B "$T/$task.py" > "$T/$task.log"
 diff -u "$task.log" "$T/$task.log"
 echo "PASS $task"
done
if [[ "$mode" = full ]];then
 bash baseline/checks/verify.sh
 echo 'PASS one-edit dependency'
 python3 -B "$T/planes.py" --full > "$T/planes.log"
 diff -u planes.log "$T/planes.log"
 echo 'PASS direct two-edit plane ranks including p=6'
else
 python3 -B "$T/planes.py" > "$T/planes.log"
 head -n 8 planes.log > "$T/subset.log"
 diff -u "$T/subset.log" "$T/planes.log"
 echo 'PASS direct two-edit plane ranks through p=5'
fi
python3 -B crosscheck.py
echo "PASS $mode"

