#!/usr/bin/env python3
import importlib.util
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

path=Path(sys.argv[1]).resolve()
spec=importlib.util.spec_from_file_location("patched",path)
v=importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
for name in ("factorial","comb","double_factorial","wallis_integral","exp_neg_bounds"):
    setattr(v,name,lru_cache(None)(getattr(v,name)))
k=F(40814503,50000000)
a,b,c=36458076,54259307,65370205
lam=F(9219,125000)
target=F(194491,312500)
K=32
assert a*a+b*b==c*c
assert 0<k<=1 and lam>0 and v.exp_neg_bounds(2*lam)[0]>=F(5,6)
data=v.recompute_mehler_hermite(k,K,52,v.pi_bounds())
ok, counts=v.certify_regime(*data,K,a,b,c,lam,target,max_leaves=100000)
assert ok and counts==(17660,15,1),counts
ok,_=v.certify_regime(*data,K,a+1,b,c,lam,target)
assert not ok
ok,_=v.certify_regime(*data,K,a,b,c,F(1,10),target)
assert not ok
print("PASS C50a >=",target,"at",(k,a,b,c,lam),"cells",counts)
print("PASS invalid frame and unsupported large-angle controls rejected.")
