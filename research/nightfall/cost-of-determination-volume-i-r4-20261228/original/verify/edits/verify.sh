#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
case "$*" in
    ""|full|core) ;;
    *) echo 'Run bash verify.sh [core|full]'; exit 2 ;;
esac
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
for task in five verify_lower verify_wide verify_lifts;do
    python3 -B "$task.py" | tee "$T/$task.log"
    diff -u "$task.log" "$T/$task.log"
done
for data in omega sizes;do
    python3 -B "print_$data.py" > "$T/$data.tex"
    diff -u "$data.tex" "$T/$data.tex"
    diff -u "../../paper/edit$data.tex" "$T/$data.tex"
done
echo 'PASS upper and lower certificates, corruption controls, printed tables'
if [[ "$*" == core ]];then exit 0;fi
for task in check_moments planes_direct edges test_lift moments order_audit windows;do
    python3 -B "$task.py" >"$T/$task.log"
    diff -u "$task.log" "$T/$task.log"
    echo "PASS $task"
done
cp make_lower.py "$T"
mkdir "$T/input"
cp input/planes.py "$T/input"
(cd "$T";python3 -B make_lower.py >lower.log)
diff -u lower.log "$T/lower.log"
cmp lower.json "$T/lower.json"
echo 'PASS lower witness regeneration'
if [[ "$*" == full ]];then
    bash input/verify.sh full | tee "$T/original-replay.log"
    diff -u original-replay.log "$T/original-replay.log"
fi
echo 'PASS requested checks'

