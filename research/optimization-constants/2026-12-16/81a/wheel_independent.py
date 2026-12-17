#!/usr/bin/env python3
"""Check the wheel oscillation using a single permitted-set permutation per divisor."""
from itertools import combinations
from math import prod
from functools import lru_cache
import numpy as np,sys
ps=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79)
k,n=map(int,sys.argv[1:])
A,B=ps[:k],ps[k:n]
q=prod(A);m=prod(p-2 for p in A)
v=np.arange(q,dtype=np.int64)
good=np.ones(q,dtype=bool)
for p in A:
    t=6*v%p
    good&=(t!=1)&(t!=p-1)
base=v[good];assert len(base)==m
before=q*np.arange(m,dtype=np.int64)
@lru_cache(None)
def width(d):
    # Multiplication by an inverse permutes classes, not just the discarded ones.
    wh=np.zeros(q,dtype=bool)
    wh[base*d%q]=True
    r=np.flatnonzero(wh)
    assert len(r)==m
    f=before-m*r
    return int(f.max()-f.min()+q)
tot=0
for l in range(len(B)+1):
    for d in map(prod,combinations(B,l)):
        inv=pow(d,-1,q)
        tot+=(1<<l)*width(min(inv,q-inv))
print(k,n,q,m,tot,(tot+q-1)//q,flush=True)
if (k,n)==(6,18):assert tot==25878652068445 and (tot+q-1)//q==16007926
