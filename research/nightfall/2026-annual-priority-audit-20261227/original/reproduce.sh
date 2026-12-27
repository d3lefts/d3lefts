#!/bin/sh
set -eu
cd "$(dirname "$0")"
DIR=$(mktemp -d)
trap 'rm -rf "$DIR"' EXIT
python3 audit.py > "$DIR/audit.log"
cmp audit.log "$DIR/audit.log"
python3 clock_check.py > "$DIR/clock_check.log"
cmp clock_check.log "$DIR/clock_check.log"
g++ -std=c++17 -O3 -Wall -Wextra shuffle.cpp -o "$DIR/shuffle"
"$DIR/shuffle" > "$DIR/shuffle.log"
cmp shuffle.log "$DIR/shuffle.log"
if [ "${CHECK_UB:-0}" = 1 ]; then
  g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all shuffle.cpp -o "$DIR/sanitized"
  "$DIR/sanitized" > "$DIR/ubsan.log"
  cmp shuffle.log "$DIR/ubsan.log"
fi
printf '%s\n' 'All expected outputs matched.'

