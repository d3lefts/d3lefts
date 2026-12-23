#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=0dc35ec6af0658aa90d12350e8fb63634c8ea228
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
if [[ $# == 0 ]]; then
  git clone -q https://github.com/theslyprofessor/centered-maximal-c47a.git "$dir/inc"
  git -C "$dir/inc" checkout -q "$pin"
  set -- "$dir/inc/c47a_r4_certificate.json" "$dir/inc/overlay_r4_dense.txt"
elif [[ $# != 2 ]]; then
  printf 'usage: bash replay.sh [Kawane.json Tiruviluamala-overlay.txt]\n' >&2
  exit 1
fi
python3 -W error replay.py "$1" "$2"
