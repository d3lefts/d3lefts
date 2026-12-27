#!/usr/bin/env python3
"""Exact finite regression checks for v3 extensions, not universal theorem proofs.
Lagrange basis implementation independent of the repository's matrix inversion checker.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
import json

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def ev(a,t):
    r=F(0)
    for v in reversed(a): r=r*t+v
    return r

def roots(ts):
    a=[F(1)]
    for t in ts: a=mul(a,[-t,F(1)])
    return a

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sq(a): return dot(a,a)
def d2(a,b): return min(sq([x-y for x,y in zip(a,b)]),sq([x+y for x,y in zip(a,b)]))
def an(a,e): return sq(a[:-1])+e*e*a[-1]**2

def polynomial_checks():
    rng=Random(20261124)
    constants=[]; probes=0; fibers=0; branches={'near':0,'away':0}
    for n in range(2,6):
        d=n-1; m=2*d; ts=[F(i,m) for i in range(m)]
        bases=[]
        for i,t in enumerate(ts):
            a=roots([z for j,z in enumerate(ts) if j!=i]); den=ev(a,t)
            a=[x/den for x in a]
            assert [ev(a,z) for z in ts]==[F(j==i) for j in range(m)]
            bases.append(a)
        S=sum(abs(x) for a in bases for x in a)
        M=4**d*(F(n,2)*S+2**m); K=16*max(1,M)
        assert (S,M,K)==[(5,36,576),(209,5272,84352),(10625,1364096,21825536),(580865,371819136,5949106176)][n-2]
        constants.append({'n':n,'S':int(S),'M':int(M),'K':int(K)})
        W=roots(ts)
        for _ in range(100):
            a=[F(rng.randrange(-7,8),11) for _ in range(n)]; b=[F(rng.randrange(-7,8),13) for _ in range(n)]
            h=mul(a,b); lead=h[-1]; j=[h[k]-lead*W[k] for k in range(m)]
            assert j==[sum(ev(h,t)*basis[k] for t,basis in zip(ts,bases)) for k in range(m)]
            assert 16**d*sq(h)>=sq(a)*sq(b)
            probes+=1
        def check(x,y,e,branch):
            nonlocal fibers
            assert sq(x)<=1 and sq(y)<=1
            for t in ts:
                v=[t**k for k in range(d)]+[e*t**d]
                a,b=dot(v,x)**2/sq(v),dot(v,y)**2/sq(v)
                h=(a+b)/2
                assert abs(a-h)<=e*e and abs(b-h)<=e*e
            p=[(a+b)/2 for a,b in zip(x,y)]; q=[(a-b)/2 for a,b in zip(x,y)]
            assert an(p,e)*an(q,e)<=(M*e*e)**2
            if branch=='away':
                assert sq(x[:-1])>(K*e)**2 and d2(x,y)<F(1,16)
            else:
                assert max(sq(x[:-1]),sq(y[:-1]))<=(K*e)**2
                z=[F(0)]*d+[F(1,2)]
                assert max(d2(x,z),d2(y,z))<=(F(1,2)+K*K*e*e)**2
            fibers+=1; branches[branch]+=1
        for k in range(1,21):
            e=F(1,8*K*k); x=[F(1,2)]+[F(0)]*d; y=[F(1,2)+e*e/4]+[F(0)]*d
            check(x,y,e,'away')
            a=roots(ts[:d]); b=roots(ts[d:]); p=[e*t/4 for t in a[:-1]]+[F(1,4)]; q=[e*t/4 for t in b[:-1]]+[F(1,4)]
            check([u+v for u,v in zip(p,q)],[u-v for u,v in zip(p,q)],e,'near')
    return {'constants':constants,'interpolation_product_probes':probes,'feasible_pairs':fibers,'branches':branches}

def prefix_checks():
    count=0
    for z in product(map(F,[-2,-1,0,1,2]),repeat=4):
        # nonlinear bidiagonal calibration from the full-rank source
        x=[z[0]]+[z[i]-z[i-1]**2*(z[0] if i==1 else F(0)) for i in range(1,4)]
        for i in range(1,4): x[i]=z[i]-z[i-1]**2*x[i-1]
        w=[x[0]]
        for i in range(1,4): w.append(x[i]+w[-1]**2*x[i-1])
        assert tuple(w)==z
        count+=1
    return count

def erasure_checks():
    count=0
    for sigma in [F(0),F(1,16),F(1,4),F(1,2),F(1),F(2)]:
        for x in product([F(i,4) for i in range(-4,5)],repeat=2):
            if sq(x)>min(1,2*sigma): continue
            h=[]
            for j in range(5):
                # Rational unit rows whose choice depends on the observed prefix.
                t=F(j,4)+sum(h)
                a=((1-t*t)/(1+t*t),2*t/(1+t*t))
                assert sq(a)==1
                val=dot(a,x)**2; err=sigma-val
                assert abs(err)<=sigma
                h.append(val+err)
            assert h==[sigma]*5; count+=1
    return count

if __name__=='__main__':
    print(json.dumps({'status':'PASS','scope':'finite exact regression checks, not theorem certification', 'polynomial':polynomial_checks(),'prefix_inverse_cases':prefix_checks(),'erasure_transcripts':erasure_checks()},indent=2))
