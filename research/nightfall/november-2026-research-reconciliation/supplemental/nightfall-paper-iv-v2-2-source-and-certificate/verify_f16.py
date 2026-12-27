#!/usr/bin/env python3
"""Exact replay of inherited #243/#255 packets and new rank-phase count table.
Field F2[z]/(z^4+z+1), integer bit masks. Source: Paper C and PRs #243/#255/#252.
"""
from itertools import product

def mul(a,b):
    out=0
    while b:
        if b&1:out^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return out

def cube(x):return mul(mul(x,x),x)
def read(row,phases):
    v=0
    for a,h in zip(row,(1,)+phases):v^=mul(a,h)
    return cube(v)
H=tuple(h for h in range(1,16) if cube(h)==1)
assert H==(1,6,7) and len({cube(h) for h in range(16)})==6
# The 27-state adaptive packet is inherited from Tessera #255; Ryev #252 audited it.
second={0:(0,0,0,1),1:(1,0,2,8),8:(0,1,4,8),10:(0,1,2,4),12:(0,1,8,4),15:(0,1,2,4)}
seen=set(); fibers={}
for s in product(H,repeat=3):
    a=read((1,2,3,4),s); b=read(second[a],s)
    assert (a,b) not in seen;seen.add((a,b));fibers[a]=fibers.get(a,0)+1
assert len(seen)==27
print('PASS 27-state packet',sorted(fibers.items()))
rows=((14,12,15,3,7),(15,4,9,6,8),(5,5,3,14,6))
assert len({tuple(read(row,s) for row in rows) for s in product(H,repeat=4)})==81
print('PASS 81-state fixed packet')
assert len({read((1,2), (h,)) for h in H})==3
print('PASS one-phase remainder')
def lb(m):
    n=0
    while 6**n<3**m:n+=1
    return n
upper=[0]
for m in range(1,30):
    upper.append(min(upper[m-b]+c for b,c in [(1,1),(3,2),(4,3)] if b<=m))
for k in range(1,14):
    l,u=k+lb(k-1),k+upper[k-1]
    assert l<=u
    if k not in (9,12): assert l==u
    else:assert u==l+1
    print('F16',k,l,u)
