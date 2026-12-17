#!/bin/sh
# One-command replay for C_68a >= 5275503/10000000 = 0.5275503.
# Needs: python3 (3.10+), a C99 compiler (cc), curl, patch, and python-flint (pip install python-flint) for check 2.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
W="$HERE/work"; rm -rf "$W"; mkdir -p "$W"; cd "$W"
RAW=https://raw.githubusercontent.com/theslyprofessor/korenblum-c68a/841d6aa44344bee923a85f5813e4d4988ef68dd0
curl -sSfO "$RAW/verify_c68a.py"; curl -sSfO "$RAW/c68a_sweep_u128.c"
cat > pins.sha256 <<'PINS'
80ae3cf2713167b5616191b821893ecd934c97f486434cee4e83b0596ceaf520  verify_c68a.py
2dc02b2c4085fa8bf94be9c019d337b994882603dd863ad4a4008545b909ec69  c68a_sweep_u128.c
PINS
sha256sum -c pins.sha256
cp verify_c68a.py verify_c68a_0.5275503.py
patch -s verify_c68a_0.5275503.py < "$HERE/verify_c68a.patch"
cp "$HERE/c68a_cert_0.5275503.json" .
echo "=== Check 1: Tir2026-68a verifier (adapted), 260-bit rationals + zero-float C99 u128 sweep, 6 red controls ==="
python3 -W error verify_c68a_0.5275503.py
echo "=== Check 2: independent Arb ball-arithmetic checker, own tails, every degree ==="
python3 -I "$HERE/check68a_arb.py" c68a_cert_0.5275503.json
echo "=== Check 2 negative controls (each must be REJECTED) ==="
for a in "--c 0.52755031" "--scale-radial 9999999/10000000" "--scale-radial 10000001/10000000" "--drop-kernel"; do
  rc=0; python3 -I "$HERE/check68a_arb.py" c68a_cert_0.5275503.json $a > ctl.log 2>&1 || rc=$?
  tail -n 1 ctl.log
  if [ "$rc" -ne 1 ]; then echo "CONTROL NOT REJECTED (rc=$rc): $a"; exit 1; fi
done
echo "ALL REPLAY CHECKS PASSED: C_68a >= 0.5275503"
