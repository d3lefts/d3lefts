#!/usr/bin/env python3
"""Exact finite replays of stated capacity witnesses; no search or floating arithmetic."""
from itertools import product

def cube(p,weights):
    r=len(weights[0]); T={(0,)*r}
    for w in weights:
        shifted={tuple((a+b)%p for a,b in zip(x,w)) for x in T}
        assert not T&shifted
        T |= shifted
    return T

def translate(p,T,c):
    return {tuple((a+b)%p for a,b in zip(x,c)) for x in T}

def diamond(p,l):
    D=2**l
    W=[(2**i,0) for i in range(l)]+[(0,2**i) for i in range(l)]+[(D,D//2),(D,-D//2)]
    h=(max(4*D-p-1,0),5*D//2-1)
    return W,h

def digits(p):
    u=p.bit_length()-1; v=((p-1)//2).bit_length()-1; w=((p+1)//2).bit_length()-1
    # Convert the signed digit rows to their equivalent translated binary cubes.
    if 2*w>=v+u:
        return [(2**(i+1),0) for i in range(w)]+[(0,2**(i+1)) for i in range(w)],(0,0)
    return [(2**(i+1),0) for i in range(v)]+[(0,2**(i+1)) for i in range(u)],(1,1-2**u)

def squares2(p,T,c):
    n=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
    V=translate(p,T,c)
    return {((a*a+n*b*b)%p,2*a*b%p) for a,b in V},n

for p,m in [(3,2),(5,3),(7,4),(11,5),(13,6),(23,7),(29,8),(61,10),(127,12)]:
    if p in (3,5,7,11): W,c=digits(p)
    elif p==23: W=[(1,0),(2,0),(4,0),(8,0),(0,1),(0,2),(0,4)]; c=(4,4)
    else:
        l={13:2,29:3,61:4,127:5}[p]; W,h=diamond(p,l);c=tuple((-x*pow(2,-1,p))%p for x in h)
        T=cube(p,W); assert all(tuple((a-b)%p for a,b in zip(h,x)) not in T for x in T)
    T=cube(p,W); out,n=squares2(p,T,c)
    assert len(W)==m and len(T)==len(out)==2**m
    cap=min((p*p+1)//2,1+p*(p-1)//2)
    assert 2**m<=cap<2**(m+1)
    print(f'PASS Q={p*p} signs={m} squared_outputs={len(out)} modulus=t^2-{n} capacity_cap={cap}')
# Odd degree, diamond plus unrestricted additive cylinder, actual multiplication mod t^3-2.
p=13; W,h=diamond(p,2); T=cube(p,[(*x,0) for x in W]+[(0,0,1),(0,0,2),(0,0,4)])
assert 2 not in {pow(a,3,p) for a in range(p)}
c=tuple((-x*pow(2,-1,p))%p for x in (*h,0))
def square3(x):
    z=[0]*5
    for i,a in enumerate(x):
        for j,b in enumerate(x):z[i+j]+=a*b
    for j in (4,3):z[j-3]+=2*z[j]
    return tuple(v%p for v in z[:3])
assert len(T)==len({square3(x) for x in translate(p,T,c)})==512
print('PASS GF(13^3) diamond shield: 512 distinct literal squares')
# Test the uniform diamond hole for several integer moduli (including composite boundaries).
for D in (4,8,16,32):
    for p in range(3*D,4*D+3):
        l=D.bit_length()-1; W,h=diamond(p,l); T=cube(p,W)
        assert len(T)==4*D*D
        assert all(tuple((a-b)%p for a,b in zip(h,x)) not in T for x in T)
print('PASS additive diamond hole for all 72 selected moduli')
