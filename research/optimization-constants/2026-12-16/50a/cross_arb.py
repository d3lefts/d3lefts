#!/usr/bin/env python3
"""Independent Arb tiling; uses AM–GM only for the new two-product bound."""
from flint import arb, fmpq, ctx
from fractions import Fraction as F
from pathlib import Path
import sys
import hashlib
import importlib.util
K=32
ctx.prec=192
src = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).parent/"inc"/"certify_c50a.py"
assert hashlib.sha256(src.read_bytes()).hexdigest()=="65fb0ba0daba403e82b325e014fda53c52632b78d0cc4f1815228a681e109594"
spec=importlib.util.spec_from_file_location("pinned",src)
base=importlib.util.module_from_spec(spec); spec.loader.exec_module(base)
data=base.recompute_mehler_hermite(F("0.81629006"),K,52,base.pi_bounds())
Q=lambda x:arb(fmpq(x.numerator,x.denominator))
C=[[(Q(a),Q(b)) for a,b in arr] for arr in data]
target=Q(F("0.6223712"))
lam=Q(F(".073752"))
sp=Q(F(36458076,65370205)); cp=Q(F(54259307,65370205))
a2=sp*sp; b2=cp*cp; a2b=2*sp*cp
v2=(1-(-2*lam).exp())
assert (-2*lam).exp()>=Q(F(5,6))
def series(arr,lo,hi,start):
    lx,ux=Q(lo),Q(hi)
    l=arb(0); h=arb(0); w=arb(0)
    for i in range(start,K+1,2):
        A,B=arr[i]
        l+=A*lx**i; h+=B*ux**i; w+=A
    h+=(1-w)*ux**(K+2-start)
    return l,h

def ok(left,right,reg):
    a0,a1=series(C[0],left,right,1)
    e0,e1=series(C[1],left,right,0)
    o0,o1=series(C[2],left,right,1)
    if reg==3:
        return 1-a1-v2*(a2*e1+b2*o1)>=target*(1-3*Q(left))
    z=max(F(0),(3*left-1)/2)
    t=(-lam*(1-Q(z))).exp(); P=t*t
    xy=(1-(-2*lam*Q(z)).exp()).sqrt()*t*a2b*(e0+o0) if z else arb(0)
    d=(a2*e1-b2*o0).upper()
    if d<0:d=arb(0)
    h0=P*a0-(1-P)*d
    cap=(1-3*left)/2
    if cap<=0:
        return 1+P*a0+xy>=target*(1+3*Q(right))
    if 1+h0+xy>=target*(1+3*Q(right)):
        return True
    if a0<d:
        return False
    u=(lam*Q(cap)).expm1()
    return 1+P*((a0*a0-d*d)*(1-u/5)).sqrt()+xy>=target*(1+3*Q(right))

for lo,hi,reg in [(F(1,3),F(1),1),(F(0),F(1,3),2),(F(0),F(1,3),3)]:
    n=0;q=[(lo,hi)]
    while q:
        l,h=q.pop()
        if ok(l,h,reg): n+=1;continue
        assert h-l>F(1,10**9),(reg,l,h)
        m=(l+h)/2;q.extend(((l,m),(m,h)))
    print("PASS Arb AM–GM region",reg,"leaves",n,flush=True)
