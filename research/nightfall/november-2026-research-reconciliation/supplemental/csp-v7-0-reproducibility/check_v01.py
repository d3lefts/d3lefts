#!/usr/bin/env python3
"""Exact finite controls, not a physical-gravity simulation or proof audit."""
from fractions import Fraction as F
from collections import Counter
from itertools import product

def diffs(s): return Counter(x-y for x in s for y in s)
a=(0,1,4,10,12,17); b=(0,1,8,11,13,17)
assert diffs(a)==diffs(b)
assert a!=b and tuple(sorted(17-x for x in a))!=b
assert F(sum(a),6)!=F(sum(b),6)
# Independent direct polynomial autocorrelation convolution.
def autocorr(s):
    p=[int(i in s) for i in range(18)]
    return [sum(p[i]*p[i-k] for i in range(18) if 0<=i-k<18) for k in range(-17,18)]
assert autocorr(a)==autocorr(b)
# Exact equal-weight two-level area model, normalized by reference area.
# Mean is q, variance is q^2/16; q=Omega^2, spectral values 3q/4,5q/4.
for h,t,r in product([F(1,2),F(1),F(2)], [F(-1),F(-2),F(-3)], [F(1,8),F(1,4)]):
    q=1/(h*t)**2; values=(3*q/4,5*q/4)
    m=sum(values)/2; v=sum((x-m)**2 for x in values)/2
    assert m==q and v==q*q/16 and 4*v==(values[1]-values[0])**2
    # Reference area is 4*pi*r^2; cancel pi symbolically.
    area_over_pi=4*r*r*m
    assert area_over_pi/(4*r*r)==q
# Spherical mean of a quadratic q(x)=c+b.x+x^T M x, computed
# independently by the degree-two exact six-axis quadrature on S^2.
count=0
for c,bx,by,bz,xx,yy,zz in product(range(1,4),range(-1,2),range(-1,2),range(-1,2),range(3),range(3),range(3)):
    r=F(1,4); B=(bx,by,bz); D=(xx,yy,zz)
    samples=[c+B[i]*s*r+D[i]*r*r for i in range(3) for s in (-1,1)]
    assert sum(samples)/6==c+r*r*sum(D)/3
    count+=1
print('PASS: two independent integer homometry checks; 18 exact two-level controls;',count,'quadratic spherical-mean controls.')
