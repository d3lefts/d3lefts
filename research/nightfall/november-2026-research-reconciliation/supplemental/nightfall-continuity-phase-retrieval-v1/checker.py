#!/usr/bin/env python3
"""Exact consistency checks for NIGHTFALL continuous-policy/noisy-feedback results.
Checks arithmetic and finite witnesses; NOT a proof of topology or of IVT.
Python 3.11+, stdlib only.
"""
from fractions import Fraction
from itertools import product
from math import ceil, isqrt
import hashlib


def power_two_family(r):
    assert r >= 2
    n = 2**r + 1
    m_lower = 2**(r+1)
    assert m_lower == 2*n-2
    return (n, n+1, m_lower, 2*n-1)


def explicit_continuous_last_row_collision():
    # n=3, constant continuous final row (1,1,1).
    # x=(1/2,-1/2,1), y=(-1/2,1/2,1).
    a = (Fraction(1),) * 3
    x = (Fraction(1,2),Fraction(-1,2),Fraction(1))
    y = (Fraction(-1,2),Fraction(1,2),Fraction(1))
    assert x != y and x != tuple(-v for v in y)
    assert tuple(v*v for v in x) == tuple(v*v for v in y)
    assert sum(ai*xi for ai,xi in zip(a,x))**2 == sum(ai*yi for ai,yi in zip(a,y))**2
    return x,y


def exact_signed_code_gap(n):
    # Using rational squared-output values for normalized signed input x_i=s_i/sqrt(n)
    # and normalized row a_i=2^i/sqrt(S) where S=sum 4^i.
    # The square observations are rational: (sum s_i 2^i)^2/(n*S).
    assert n >= 2
    S = sum(4**i for i in range(n))
    # Fix the last sign positive as representative modulo global sign.
    outputs = {}
    for sg in product((-1,1), repeat=n-1):
        signs = tuple(sg)+(1,)
        weighted = sum(signs[i]*2**i for i in range(n))
        obs = Fraction(weighted**2, n*S)
        assert obs not in outputs, (signs,outputs.get(obs))
        outputs[obs] = signs
    yy = sorted(outputs)
    gaps = [(yy[i+1]-yy[i], outputs[yy[i]], outputs[yy[i+1]]) for i in range(len(yy)-1)]
    gap, x, y = min(gaps)
    assert len(yy) == 2**(n-1)
    assert gap <= Fraction(1,2**(n-1)-1)
    return {"dimension":n, "classes":len(yy), "row_norm_squared":Fraction(1),
            "smallest_gap":gap,"packing_bound":Fraction(1,2**(n-1)-1),"witness_signs":(x,y)}


def grid_budget(n, r):
    assert n>=2 and r>=1
    N = 2**(n-1)
    # exact integer root via bounded binary search (no floating-point rounding)
    lo,hi=1,N
    while lo < hi:
        mid=(lo+hi+1)//2
        if mid**r<N: lo=mid
        else: hi=mid-1
    L=lo
    assert L**r<N and (L+1)**r >= N
    return N,L,Fraction(1,2*L)

if __name__=="__main__":
    for r in range(2,7):
        print("TOPOLOGY",r,"n/adaptive/continuous-lower/fixed:",power_two_family(r))
    print("IVT_EXAMPLE",explicit_continuous_last_row_collision())
    for n in (3,5,9):
        record=exact_signed_code_gap(n)
        print("SIGN_CODE",record)
    for r in (1,2,3,4):
        print("NOISY_FEEDBACK_GRID", "n=9", "r=",r,"N,L,noise_threshold=",grid_budget(9,r))
