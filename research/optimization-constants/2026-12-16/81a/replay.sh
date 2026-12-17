#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
sha256sum -c SHA256SUMS.txt
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -gt 0 ]; then
    src=$(realpath "$1")
else
    src="$tmp/source.zip"
    curl -A 'Mozilla/5.0' --retry 2 -fLsS 'https://zenodo.org/api/records/24686577/files/Brun_Constant_v1_Lean.zip/content' -o "$src"
fi
unzip -p "$src" verification/certificates/chaffin-twin-blocks.txt.xz > "$tmp/blocks.xz"
(cd "$tmp"; echo 'f4d044da832be3dff4b86b73972ff231c7a8a740c6f9dcc766ddb155892bb748  blocks.xz'|sha256sum -c)
xz -dc "$tmp/blocks.xz" > "$tmp/blocks.txt"
"${CXX:-c++}" -std=c++17 -O3 "$ROOT/wheel_multi.cpp" -o "$tmp/wheel"
"${CXX:-c++}" -std=c++17 -O3 "$ROOT/independent.cpp" -lgmpxx -lgmp -o "$tmp/independent"
"$tmp/wheel" 6 18 | awk '{print $1,$2,$3,$4,$5,$6}' > "$tmp/wheel1"
"${PYTHON:-python3}" "$ROOT/wheel_independent.py" 6 18 > "$tmp/wheel2"
echo '6 18 1616615 378675 25878652068445 16007926' | cmp - "$tmp/wheel1"
cmp "$tmp/wheel1" "$tmp/wheel2"
"${PYTHON:-python3}" "$ROOT/tighten18.py" "$tmp/blocks.txt" 16007926 "$tmp/result.json"
cmp "$ROOT/expected.json" "$tmp/result.json"
"$tmp/independent" "$tmp/blocks.txt" 18 16007926 539761541031977247 5402749404621432583 > "$tmp/out"
cmp "$ROOT/integer_checksum.txt" "$tmp/out"
echo 'PASS: independent exact checks agree; B > 1.841801696727904.'
