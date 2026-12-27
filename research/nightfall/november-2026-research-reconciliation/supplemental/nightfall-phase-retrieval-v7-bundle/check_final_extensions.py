#!/usr/bin/env python3
"""Exact finite regression checks, not a proof of topology or noise theorems."""
from fractions import Fraction as F
from math import comb
from random import Random
import json

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def minus(x,y): return plus(x,neg(y))
def norm2(x): return dot(x,x)
def scale(x,t): return tuple(a*t for a in x)
def A(h,x,j):
    # Odd nonlinear, with history-dependent coefficients.
    return tuple((1+sum(h))*a**3+(j+1)*a*norm2(x) for a in x[:2])
def hist(x):
    h=()
    for j in range(4): h+= (norm2(A(h,x,j)),)
    return h

def chars(u,v):
    x,y=plus(u,v),minus(u,v); h,k=hist(x),hist(y)
    return tuple(plus(A(h[:j],x,j),A(k[:j],y,j)) if j%2==0 else minus(A(h[:j],x,j),A(k[:j],y,j)) for j in range(4))

def main():
    parity=0
    for n in range(2,8193):
        a=n-1
        assert ((a&(a-1))==0)==any(not ((a-p)&(a-q)) for p,q in ((0,0),(1,0),(0,1)))
        if n<=256:
            assert bool(comb(2*a-1,a-1)%2)==(a&(a-1)==0)
        parity+=1
    rng=Random(20261124); nonlinear=0; gain=0; sphere=0; annulus=0
    for _ in range(200):
        u=tuple(F(rng.randint(-4,4),5) for j in range(4)); v=tuple(F(rng.randint(-4,4),5) for j in range(4))
        g=chars(u,v)
        for su,sv in ((-1,1),(1,-1),(-1,-1)):
            assert chars(scale(u,su),scale(v,sv))==tuple(scale(z,su if j%2==0 else sv) for j,z in enumerate(g)); nonlinear+=1
        t=F(rng.randint(-20,20),7); rho=F(rng.randint(0,20),7)
        z1=rho*(1-t*t)/(1+t*t); z2=rho*2*t/(1+t*t)
        a,b,c=(rho+z1)/(2*(1+rho)),z2/(2*(1+rho)),(rho-z1)/(2*(1+rho))
        assert a>=0 and c>=0 and a*c==b*b and a+c==rho/(1+rho); gain+=1
        x=tuple(F(rng.randint(-8,8),9) for j in range(4)); y=tuple(F(rng.randint(-8,8),9) for j in range(4))
        lhs=sum((a*b-c*d)**2 for a,c in zip(x,y) for b,d in zip(x,y))
        assert lhs==(norm2(x)-norm2(y))**2+2*(norm2(x)*norm2(y)-dot(x,y)**2); sphere+=1
        # Exact comparison-radii inequalities (no square roots needed).
        r=F(rng.randint(1,9),10); R=F(1); S=(R*R+r*r)/2; P0=(R*R-r*r)/4
        t=F(rng.randint(0,100),100); P=min(S/2,P0/t) if t else S/2
        assert P0<=P<=S/2 and r*r<=S-2*P*t<=S+2*P*t<=1
        assert ((1-r)/2)*((1+r)/2)==P0; annulus+=1
    print(json.dumps(dict(status='PASS',scope='exact finite regression, not theorem certification',one_lift_dimensions=parity,nonlinear_character_checks=nonlinear,zero_gain_matrix_checks=gain,spherical_rank_one_identities=sphere,annular_comparison_radii_checks=annulus),indent=2))
if __name__=='__main__': main()
