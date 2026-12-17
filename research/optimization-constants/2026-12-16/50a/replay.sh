#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=5809df6c71a587a599390cc5c8bd9352fe9ae8ad
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [[ $# == 0 ]]; then
  curl -fsSL "https://raw.githubusercontent.com/theslyprofessor/quantum-maxcut-c50a/$pin/certify_c50a.py" -o "$tmp/upstream.py"
else
  cp "$1" "$tmp/upstream.py"
fi
python3 -W error sos_identity.py
python3 -W error sos_patch.py "$tmp/upstream.py" > "$tmp/patched.py"
python3 -W error verify.py "$tmp/patched.py"
if [[ "${ARB_RECHECK:-0}" == 1 ]]; then python3 -W error cross_arb.py "$tmp/upstream.py"; fi
