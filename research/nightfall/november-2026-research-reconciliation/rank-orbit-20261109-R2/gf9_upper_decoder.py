#!/usr/bin/env python3
"""Independent algebraic construction verifier for GF(9)=F3[z]/(z^2+1).
Verification is symbolic at the 2-sign pair level plus 16384 full-support
relative sign patterns at dimension 15 and deterministic random nonzero/zero
amplitude tests. Does not claim exhaustive testing of 9^15 signals.
"""
from itertools import product
from random import Random

def a(x): return (x%3, x//3)
def e(x,y): return (x%3) + 3*(y%3)
def plus(x,y):
    u,v=a(x); s,t=a(y); return e(u+s,v+t)
def times(x,y):
    u,v=a(x); s,t=a(y); return e(u*s-v*t,u*t+v*s)
def sq(x): return times(x,x)
def neg(x): return e(-a(x)[0],-a(x)[1])
def inv(x):
    assert x!=0
    for y in range(1,9):
        if times(x,y)==1: return y
    raise AssertionError('bad field')
def sqrt(y):
    for x in range(9):
        if sq(x)==y: return x
    raise AssertionError('non-square')

z=3
A=plus(1,z)

def pair_measure(i,j,amp1,amp2,anchor):
    # All amplitudes are nonzero, and actual signal entries are +/- amplitude.
    q1=times(inv(anchor),anchor)  # normalized anchor reading is +1
    # phase relative to anchor: actual signal values i,j divided by selected roots
    q2=times(inv(amp1),i)
    q3=times(inv(amp2),j)
    return sq(plus(times(A,q1),plus(q2,times(z,q3))))

def decoder(values):
    k=len(values)
    ys=[sq(y) for y in values]
    us=[sqrt(y) if y else 0 for y in ys]
    supp=[i for i in range(k) if ys[i]!=0]
    if not supp:return (0,)*k, k
    anchor=supp[0]
    other=supp[1:]
    signs={anchor:1}
    mapping={}
    for s,t in product((1,2),repeat=2):
        out=sq(plus(A,plus(s,times(z,t))))
        assert out not in mapping
        mapping[out]=(s,t)
    assert len(mapping)==4
    for j in range(0,len(other),2):
        if j+1<len(other):
            i1,i2=other[j],other[j+1]
            # Issue an actual K-linear row: coefficients depend only on the
            # coordinate squares through chosen roots us, never on raw signs.
            row=plus(times(times(A,inv(us[anchor])),values[anchor]),
                plus(times(inv(us[i1]),values[i1]),
                     times(times(z,inv(us[i2])),values[i2])))
            observed=sq(row)
            signs[i1],signs[i2]=mapping[observed]
        else:
            i1=other[j]
            observed=sq(plus(times(inv(us[anchor]),values[anchor]),
                             times(inv(us[i1]),values[i1])))
            signs[i1]=(2 if observed==0 else 1)
    out=[0]*k
    for i in supp:out[i]=times(us[i],signs[i])
    charged=k+(len(other)+1)//2
    return tuple(out),charged

def is_equivalent(v,w):
    return tuple(v)==tuple(w) or tuple(neg(x) for x in v)==tuple(w)

def test():
    assert [sq(plus(A,plus(s,times(z,t)))) for s,t in product((1,2),repeat=2)]==[6,1,2,0]
    assert all(sq(x)==sq(neg(x)) for x in range(9))
    assert all(x in (1,2) for x in [times(t, inv(sqrt(sq(t)))) for t in range(1,9)])
    k=15
    for tail in product((1,2),repeat=k-1):
        values=(1,)+tail
        got,nq=decoder(values)
        assert nq==22 and is_equivalent(values,got),(values,got,nq)
    rng=Random(20261109)
    for j in range(4000):
        values=tuple(rng.randrange(9) for _ in range(15))
        got,nq=decoder(values)
        assert nq<=22 and is_equivalent(values,got),(j,values,got,nq)
    assert decoder((0,)*15)==((0,)*15,15)
    print('PASS: pair output truth table, 16384 full-support relative phase words, 4000 seeded all-amplitude vectors, zero signal')

if __name__=='__main__':test()
