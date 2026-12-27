#!/usr/bin/env python3
"""Rational interval check of the imported MRRW diagonal test (BSS §3.2).
No floating point used in acceptance tests.  Bounds are strictly below the true
inverse diagonal crossing, not rounded table entries treated as exact.
"""
from fractions import Fraction as F
from math import isqrt

def log_unit(x,n=24):
    assert 1<=x<=2
    z=(x-1)/(x+1); z2=z*z; p=z; s=F(0)
    for j in range(n):
        s+=2*p/(2*j+1);p*=z2
    return s,s+2*p/((2*n+1)*(1-z2))

def log_bounds(x):
    assert x>0
    e=0
    while x<1: x*=2;e-=1
    while x>2: x/=2;e+=1
    a,b=log_unit(x); c,d=log_unit(F(2))
    return a+min(e*c,e*d), b+max(e*c,e*d)

def sqrt_bounds(x):
    scale=10**16
    a=isqrt(x.numerator*scale**2//x.denominator)
    return F(a,scale), F(a+1,scale)

for q,B in [(3,F('2.8272')),(5,F('2.4340')),(9,F('2.2062')),(16,F('2.0802'))]:
    r=1/B
    lo,hi=sqrt_bounds((q-1)*r*(1-r))
    # H_q increases on [0,1-1/q]; use upper endpoint of its argument.
    y=(q-1-(q-2)*r-2*lo)/q
    assert 0<y<F(q-1,q)
    ly,_=log_bounds(y/F(q-1)); lz,_=log_bounds(1-y); lq,_=log_bounds(F(q))
    h_upper=(-y*ly-(1-y)*lz)/lq
    assert h_upper<r, (q,B)
    print(f'PASS Q={q} lower length coefficient={B} diagonal margin > {float(r-h_upper):.9g}')
