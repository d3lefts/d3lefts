#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
import hashlib
for line in Path("SHA256SUMS").read_text().splitlines():
    sig,path=line.split("  ",1)
    if hashlib.sha256(Path(path).read_bytes()).hexdigest()!=sig:
        raise SystemExit("Hash mismatch in "+path)
print("PASS SHA256SUMS")
PY
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for pair in "verify v" "covers c" "messages m" "negative neg"
do
    cmd=${pair% *}
    label=${pair#* }
    python3 "$cmd.py" >"$work/$label.log"
    diff -u "evidence/$label.log" "$work/$label.log"
    cat "$work/$label.log"
done
if [ "${1:-}" = "full" ]
then
    export OPENBLAS_NUM_THREADS=1
    python3 crosscheck.py
    python3 basis_pairs.py
    python3 generate.py >"$work/fresh.json"
    python3 verify.py "$work/fresh.json"
    echo "PASS full replay with regeneration"
fi
