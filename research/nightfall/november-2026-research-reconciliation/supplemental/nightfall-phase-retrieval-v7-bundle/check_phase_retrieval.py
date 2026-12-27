#!/usr/bin/env python3
"""Exact finite diagnostics for Paper 3 v3.0. Not a topology or theorem prover.
Uses only the Python standard library. Generated cases use rational inputs.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random
from collections import defaultdict
import json


def square_root(z):
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    assert a*a==z.numerator and b*b==z.denominator
    return Q(a,b)


def dot(a,b): return sum((x*y for x,y in zip(a,b)),Q(0))
def norm2(x): return dot(x,x)
def neg(x): return tuple(-a for a in x)
def sign_class(x): return min(tuple(x),neg(x))
def sgn(x): return (x>0)-(x<0)


def two_batch(x,R):
    d=len(x)-1
    assert norm2(x)<=R*R
    m=tuple(square_root(z*z) for z in x[:-1])
    weights=tuple(3**j for j in range(d))
    lam=1/(2*R*(sum(weights)+1))
    squares=[]
    for i in range(d):
        row=tuple(Q(1) if j==i else (lam*m[i]**2*weights[j]/max(m[i],m[j]) if max(m[i],m[j]) else Q(0)) for j in range(d))+(lam*m[i]**2/(4*R),)
        squares.append(dot(row,x)**2)
    if not any(m):
        assert all(z==0 for z in squares)
        return None
    i=min((j for j,z in enumerate(m) if z>0),key=lambda j:(m[j],j))
    a=square_root(squares[i])
    encoded=(a-m[i])/(lam*m[i]**2)
    integer=round(encoded)
    tail=4*R*(encoded-integer)
    # Independent finite candidate decoder: for small d enumerate allowed signs;
    # otherwise recover digits by modular residues (balanced ternary uniqueness).
    if d<=6:
        choices=[(0,) if j==i or m[j]==0 else (-1,1) for j in range(d)]
        fits=[z for z in product(*choices) if dot(z,weights)==integer]
        assert len(fits)==1
        digits=list(fits[0])
    else:
        digits=[]
        value=integer
        for _ in range(d):
            digit=(value+1)%3-1
            digits.append(digit); value=(value-digit)//3
        assert value==0 and digits[i]==0
    digits[i]=1
    y=tuple(z*mi for z,mi in zip(digits,m))+(tail,)
    assert y==tuple(sgn(x[i])*z for z in x)
    return y


def test_decoder():
    exact=axis=0
    for n in range(2,8):
        for x in product(map(Q,(-1,0,1)),repeat=n):
            y=two_batch(x,Q(n)); exact+=y is not None; axis+=y is None
    rng=Random(20261124)
    for n in range(2,17):
        for _ in range(160):
            x=tuple(Q(rng.randint(-5,5),2**rng.randrange(100)) for j in range(n))
            y=two_batch(x,Q(5*n)); exact+=y is not None; axis+=y is None
    return {'off_axis_exact':exact,'axis_cases':axis}


def test_algebraic_sign_fibers():
    # Finite rational sign candidates; select a Vandermonde parameter by actual
    # distinct squared values, then verify each entire fiber.
    fibers=classes=0
    for n in range(2,6):
        for m in product((0,1,2),repeat=n):
            xs={sign_class(x) for x in product(*[(Q(0),) if a==0 else (Q(-a),Q(a)) for a in m])}
            for t in range(1,10000):
                row=tuple(Q(t)**j for j in range(n))
                sq=[dot(row,x)**2 for x in xs]
                if len(set(sq))==len(xs): break
            else: raise AssertionError('finite search budget exhausted')
            assert len(set(sq))==len(xs)
            fibers+=1; classes+=len(xs)
    return {'finite_sign_fibers':fibers,'sign_classes':classes}


def test_prefix_equivariance():
    # Polynomial feedback; check true-prefix average and characters at rational pairs.
    def rows(h,n,j): return tuple(Q(i+1)+sum((Q((i+1)*(k+1)+j)*v for k,v in enumerate(h)),Q(0)) for i in range(n))
    def hist(x,m):
        h=[]
        for j in range(m): h.append(dot(rows(h,len(x),j),x)**2)
        return h
    rng=Random(155)
    count=0
    for n in range(2,6):
        for _ in range(20):
            u=tuple(Q(rng.randint(-2,2),3) for i in range(n)); v=tuple(Q(rng.randint(-2,2),3) for i in range(n))
            def g(u,v):
                hp=hist(tuple(a+b for a,b in zip(u,v)),2*n-2)
                hm=hist(tuple(a-b for a,b in zip(u,v)),2*n-2)
                out=[]
                for j in range(2*n-2):
                    b=tuple((a+c)/2 for a,c in zip(rows(hp[:j],n,j),rows(hm[:j],n,j)))
                    out.append(dot(b,u if j<n-1 else v))
                return tuple(out)
            z=g(u,v)
            assert g(neg(u),v)==tuple(-q if j<n-1 else q for j,q in enumerate(z))
            assert g(u,neg(v))==tuple(q if j<n-1 else -q for j,q in enumerate(z))
            count+=1
    return {'exact_character_cases':count}


def test_noise_constants():
    # Exact rational guards for the angular and fiber estimates, not a proof of
    # the existence of the collision or of the analytic trigonometric inequalities.
    assert Q(1,2)-Q(5,4)*Q(1,64)==Q(123,256)
    assert Q(123,256)*(1-Q(1,128)**2/2)-Q(1,128)>0
    assert (1-Q(1,64))*Q(5,6)*Q(3,4)==Q(315,512)>Q(1,2)
    assert 2*(1+Q(1,16)**2)<=Q(17,8)
    assert Q(1,128)+Q(25,64)==Q(51,128)<Q(1,2)
    assert 16+2==18
    # Zero-signal regression: orthogonal y' has norm sqrt(s), not s.
    # Use rational square-root budgets and rational unit rows on the circle.
    zero_cases=0
    for k in (8,16,32,64,128,256,1024):
        s=Q(1,k*k); x=(Q(1),Q(0)); y=(Q(0),Q(1,k))
        assert norm2(y)==s and dot(x,y)==0
        assert min(norm2(tuple(a+b for a,b in zip(x,y))),norm2(tuple(a-b for a,b in zip(x,y))))==1+s
        assert 1+s*s<1+s/2  # negative control: the misread norm s fails
        for j in range(-12,13):
            t=Q(j,5); q=((1-t*t)/(1+t*t),2*t/(1+t*t))
            assert norm2(q)==1 and dot(q,y)**2<=s
            zero_cases+=1
    # Test radial inflation and the 2D near-axis/away-axis feasible-fiber bounds.
    rng=Random(901)
    radial=0; near=0; away=0
    for _ in range(1000):
        b=Q(rng.randint(1,63),64); bprime=b+Q(1,256)
        s=bprime*bprime-b*b
        if s>Q(1,64) or bprime>1: continue
        c=b*b/2
        assert s-2*c*(bprime/b-1)>=s/2
        radial+=1
    for k in (32,64,128):
        s=Q(1,k*k); beta=Q(2,k); delta=Q(4,k)
        points=[(Q(i,64),Q(j,64)) for i in range(65) for j in range(-64,65) if i*i+j*j<=64*64]
        def obs(p): return p[0]**2,(p[0]+beta*p[1])**2/(1+beta**2)
        data=[(p,obs(p)) for p in points]
        for _ in range(20000):
            x,a=data[rng.randrange(len(data))]; y,b=data[rng.randrange(len(data))]
            if any(abs(z-w)>2*s for z,w in zip(a,b)): continue
            if min(x[0],y[0])<=delta:
                assert max(x[0]**2,y[0]**2)<=18*s
                for p in (x,y):
                    assert p[0]**2+(abs(p[1])-Q(1,2))**2<=(Q(1,2)+18*s)**2
                near+=1
            else:
                assert abs(x[0]-y[0])<=Q(1,128)
                assert abs(x[1]-y[1])<=Q(25,64)
                away+=1
    return {'exact_scalar_guards':6,'zero_signal_row_cases':zero_cases,'radial_cases':radial,'near_axis_compatible_pairs':near,'away_axis_compatible_pairs':away}


def main():
    result={'status':'PASS','scope':'exact finite diagnostics, not a theorem proof, independent human review, or Lean replay', 'decoder':test_decoder(), 'algebra':test_algebraic_sign_fibers(), 'prefix':test_prefix_equivariance(), 'noise':test_noise_constants()}
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__': main()
