#!/usr/bin/env python3
"""Independent check (python-flint Arb, not Sonny's code) of the closing step:
C_31b <= 2*log(4z)/log(lam) < claimed, for z=P_Z/Q_Z, lam=P_L/Q_L.
Usage: logbound_arb.py P_Z Q_Z P_L Q_L CLAIM_NUM CLAIM_DEN"""
import sys
from flint import arb, ctx
ctx.prec = 512
pz, qz, pl, ql, cn, cd = map(int, sys.argv[1:7])
assert 0 < 4 * pz < qz and 0 < pl < ql
b = 2 * (arb(4 * pz) / qz).log() / (arb(pl) / ql).log()
claim = arb(cn) / cd
print("enclosure of 2log(4z)/log(lam):", b.str(30, radius=True))
if not (b < claim):
    print("FAIL: bound not certified below claim"); sys.exit(1)
print(f"PASS: 2log(4z)/log(lam) < {cn}/{cd}")
