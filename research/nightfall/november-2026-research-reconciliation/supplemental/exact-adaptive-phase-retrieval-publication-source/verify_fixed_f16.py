#!/usr/bin/env python3
"""Exact mask proof for inherited #255 fixed cubic packing lower bound."""
from itertools import product, combinations

def mul(a,b):
    z=0
    for i in range(4):
        if (b>>i)&1: z ^= a<<i
    for i in range(6,3,-1):
        if (z>>i)&1: z ^= 19<<(i-4)
    return z
M=[[mul(i,j) for j in range(16)] for i in range(16)]
C=[M[M[x][x]][x] for x in range(16)]
H=[x for x in range(1,16) if C[x]==1]
assert H==[1,6,7]
states=list(product(H,repeat=3)); pairs=list(combinations(range(27),2))
masks=set(); n=0
for a in product(range(16),repeat=4):
    if next((x for x in a if x),0)!=1: continue
    n+=1
    out=[C[a[0]^M[a[1]][x]^M[a[2]][y]^M[a[3]][z]] for x,y,z in states]
    mask=sum(1<<j for j,(i,k) in enumerate(pairs) if out[i]==out[k])
    masks.add(mask)
assert n==4369 and len(masks)==439
low=min((a&b).bit_count() for a in masks for b in masks)
assert low==4
print(f'PASS rows={n} masks={len(masks)} unordered_input_pairs={len(pairs)} min_pair_collisions={low}')
