#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra replay.cpp -o "$work/replay"
"$work/replay" 4 > "$work/four_exceptions.txt" 2> "$work/four_replay.log"
"$work/replay" 5 > "$work/five_exceptions.txt" 2> "$work/five_replay.log"
for f in four_exceptions.txt five_exceptions.txt four_replay.log five_replay.log; do diff -u "$f" "$work/$f"; done
python3 check_exceptions.py > "$work/exception_check.log"
diff -u exception_check.log "$work/exception_check.log"
python3 check_small_k.py > "$work/small_k.log"
diff -u small_k.log "$work/small_k.log"
cat "$work/small_k.log"
cat "$work/four_replay.log" "$work/five_replay.log" "$work/exception_check.log"
echo 'Replay agrees with frozen outputs.'
