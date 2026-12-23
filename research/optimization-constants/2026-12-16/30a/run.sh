#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cat 30a.zip.part* >"$t/full.zip"
echo "7af2de5b95156919e2a77b63f3eea8cf46487c368a3dd37eb5507917ccf20c0b  $t/full.zip" | sha256sum -c -
python3 -I -m zipfile -e "$t/full.zip" "$t"
dir="$t/NIGHTFALL_30a_upper_12.92543"
(cd "$dir"; sha256sum -c SHA256SUMS)
cert="$dir/certificate/c30a_cert_data_NIGHTFALL.json"
python3 -I "$dir/check/check30a_upper.py" "$cert"
python3 -I audit.py "$cert"
python3 -I "$dir/check/controls_own.py" "$cert"
if [[ $# -eq 1 ]]; then bash "$dir/replay.sh" "$1"; fi
