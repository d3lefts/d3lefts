#!/usr/bin/env python3
"""Independent integer models of selected MapSynth invariants; not a Rust replay."""
from fractions import Fraction
from math import sqrt

N=32
a=[(73*i+19)%256 for i in range(N*N)]
b=[255-v for v in a]
def get(values,n,x,y):
    return values[(y%n)*n+(x%n)]
def blur_sums(values,n,r,passes):
    # Numerator only; each separable pass has denominator (2r+1)**2.
    for _ in range(passes):
        for axis in (0,1):
            values=[sum(get(values,n,i%n+(k if axis==0 else 0),i//n+(k if axis==1 else 0))
                        for k in range(-r,r+1)) for i in range(n*n)]
    return values
def varnum(v):
    return len(v)*sum(x*x for x in v)-sum(v)**2
def energies(v,n):
    den=1
    out=[]
    while True:
        blurred=blur_sums(v,n,1,2)
        d=[81*x-y for x,y in zip(v,blurred)]
        out.append(Fraction(varnum(d),len(d)**2*(81*den)**2))
        if n<=8: return out
        m=n//2
        v=[sum(get(blurred,n,2*(i%m)+x,2*(i//m)+y) for x in range(2) for y in range(2))
           for i in range(m*m)]
        n=m
        den*=324
def grain(v,n):
    z=blur_sums(v,n,2,2)
    gx=[get(z,n,i%n+1,i//n)-get(z,n,i%n-1,i//n) for i in range(n*n)]
    gy=[get(z,n,i%n,i//n+1)-get(z,n,i%n,i//n-1) for i in range(n*n)]
    return sum(x*x for x in gx),sum(y*y for y in gy),sum(x*y for x,y in zip(gx,gy))
assert sum(a)==sum(b)==130560
assert varnum(a)==varnum(b)==5726535680
assert energies(a,N)==energies(b,N)
assert grain(a,N)==grain(b,N)
assert all(x!=y for x,y in zip(a,b))
print("Brightness complement: all 1024 pixels differ; exact matching means, variance, 3 pyramid bands and grain tensor")
print("pyramid variances:", [str(x) for x in energies(a,N)])
print("grain common scaled numerator:", grain(a,N))
print("brightness pixel RMSE:",sqrt(sum((x-y)**2 for x,y in zip(a,b))/len(a)))
for t in range(100):
    h=[(73*i+53*t+i*i*t)%257 for i in range(64)]
    w=[(11*i+17*t)%13 for i in range(64)]
    flux=[]
    for i,v in enumerate(h):
        total=0
        for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
            j=((i//8+dy)%8)*8+(i%8+dx)%8
            d=h[j]-v
            c=30-w[i]-w[j]
            assert c>=0
            if abs(d)>c:
                total+=(abs(d)-c)*(1 if d>0 else -1)
        flux.append(total)
    assert sum(flux)==0
print("Antisymmetric periodic soil-creep model: 100/100 exact conservation checks")
print("Serialized calibration scalar count:", 2*2*17+4)
print("Reported size ratios in decimal units:", 11000/92, 28000/85)
