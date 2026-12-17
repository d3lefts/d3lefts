#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
if [[ $# == 0 ]]; then
    git clone -q https://github.com/theslyprofessor/caccetta-haggkvist-c96a.git "$d/inc"
    git -C "$d/inc" checkout -q 9fe1c325f1efee17faaf3cd1c4adaeb6e888c052
else
    cp -R -- "$1" "$d/inc"
fi
python3 overlay.py "$d/inc"
cd "$d/inc"
python3 -W error verify_rates.py cert_f6_monotone_ckls_0.3384.json.gz nightfall.json.gz
