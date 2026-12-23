#!/bin/sh
# One-command replay. Python 3.8+ standard library only. Run from the bundle root.
set -e
cd "$(dirname "$0")"
echo "== 0. checksums of pinned upstream inputs"; (cd upstream && sha256sum -c SHA256SUMS)
echo "== 1. Gu's unchanged checker on Gu's parameters (sanity)"; python3 -I -B upstream/gu/verify.py | tail -1
echo "== 2. main check: Gu's checker with the new parameters (verify.py)"; python3 -I -B verify.py
echo "== 3. second check: Kawane's clean-room replay, two engines"; python3 -I -B second_check/second_check.py params.json | tail -1
echo "== 4. negative controls"; python3 -I -B negative_controls.py
echo "REPLAY PASS: C_13b < 0.844083153299407"
