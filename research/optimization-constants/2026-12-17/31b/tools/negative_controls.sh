#!/usr/bin/env bash
# Negative controls on the full S**^{red}_{7,7} certificate. Each run must FAIL.
# Usage: negative_controls.sh <verifier_exact> <witness.u32> <P_L_hi> <P_L_lo>
set -uo pipefail
V="$1"; W="$2"; PLH="$3"; PLL="$4"; T=$(mktemp -d); fails=0
expect_fail() { if "$@" >/dev/null 2>&1; then echo "NC UNEXPECTEDLY PASSED: $*"; fails=1; else echo "NC rejected: ${*:2:7}"; fi; }
# NC1: lambda one unit (1e-10) below the certified spectral lower bracket
expect_fail "$V" 7 7 1617 10000 $((PLL-1)) 10000000000 "$W" 4
# NC2: witness with the start state's entry (last entry) halved
cp "$W" "$T/t.u32"; python3 -I - "$T/t.u32" <<'PY'
import sys,struct,os
p=sys.argv[1]; n=os.path.getsize(p)//4
with open(p,'r+b') as f:
    f.seek(4*(n-1)); v=struct.unpack('<I',f.read(4))[0]; f.seek(4*(n-1)); f.write(struct.pack('<I',max(1,v//2)))
PY
expect_fail "$V" 7 7 1617 10000 "$PLH" 10000000000 "$T/t.u32" 4
# NC3: claimed bound 1e-12 below the exact enclosure must be rejected by the Arb check
D=$(dirname "$0")
CL=$(python3 -I "$D/logbound_arb.py" 1617 10000 "$PLH" 10000000000 1 1 | sed -n 's/.*\[\([0-9.]*\) .*/\1/p')
CN=$(python3 -c "from decimal import Decimal as D;print(int((D('$CL')*10**12).to_integral_value(rounding='ROUND_FLOOR')))")
expect_fail python3 -I "$D/logbound_arb.py" 1617 10000 "$PLH" 10000000000 "$CN" 1000000000000
rm -rf "$T"; [ $fails -eq 0 ] && echo "ALL NEGATIVE CONTROLS REJECTED"; exit $fails
