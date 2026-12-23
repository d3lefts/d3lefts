#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=3b2855faa900a8fd67a4d424e6ec7018dc132981
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
if [[ $# == 0 ]]; then
  git clone -q https://github.com/theslyprofessor/romanoff-c45a-mod48.git "$dir/inc"
  git -C "$dir/inc" checkout -q "$pin"
else
  cp -R -- "$1" "$dir/inc"
fi
python3 refine.py "$dir/inc/verify_c45a.py" "${GRID:-fine}" > "$dir/inc/local_replay.py"
python3 -W error "$dir/inc/local_replay.py"
