#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
if [[ -f SHA256SUMS ]];then sha256sum --check --quiet SHA256SUMS; fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp ./*.py "$T/"
for task in direct dual witness check_witness erasures;do
 python3 -B "$T/$task.py" > "$T/$task.log"
 diff -u "$task.log" "$T/$task.log"
 if [[ $task == witness ]];then cmp witness.json "$T/witness.json";fi
 echo "PASS $task"
done
echo 'PASS rational and integer checks'
