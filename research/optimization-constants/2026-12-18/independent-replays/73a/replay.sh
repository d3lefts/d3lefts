#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -ftrapv "$here/verify_scan.cpp" -o "$tmp/scan"
python3 -B "$here/verify_scope.py" "$1"
python3 -B "$here/verify_overlap.py" "$1" "$2" "$tmp/scan"
python3 -B "$here/verify_d.py" "$1"
