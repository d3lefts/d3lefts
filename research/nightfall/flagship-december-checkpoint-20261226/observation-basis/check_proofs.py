#!/usr/bin/env python3
"""Finite controls on the diagonal, dyadic endpoints and adaptive linear probes.
No experiment here establishes a cardinal bound or a smooth selection theorem."""
from fractions import Fraction as Q
from itertools import product

def code_check():
    for n in range(1,12):
        sig=set()
        for menu in product([0,1],repeat=n):
            seen=tuple((x,menu[x]*b) for x in range(n) for b in [0,1])
            sig.add(tuple(seen[2*i]==seen[2*i+1] for i in range(n)))
        assert len(sig)==2**n
    for n in range(1,5):
        c=0
        for table in product([0,1],repeat=n*n):
            answer=tuple(1-table[i*n+i] for i in range(n))
            assert all(answer!=table[i*n:i*n+n] for i in range(n))
            c+=1
        print('PASS',n,'codes',c,'collision tables')
    print('PASS the full branching example through 11 possible first readings')
def trees():
    # Level k intervals are labelled by consecutive dyadic target intervals.
    for variant in [lambda n:2**n,lambda n:3**(2*n),lambda n:10**(n*n)]:
        intervals=[(Q(0),Q(1))]
        width=Q(1)
        levels=[intervals]
        for n in range(1,11):
            width=min(width/4,Q(1,1+variant(n)))
            intervals=[l for a,b in intervals for l in ((a,a+width),(b-width,b))]
            assert all(a<b and b-a<=Q(1,variant(n)) for a,b in intervals)
            assert all(r[1]<s[0] for r,s in zip(intervals,intervals[1:]))
            levels.append(intervals)
        for depth,level in enumerate(levels):
            for j,(L,R) in enumerate(level):
                # Nonlinear change of output labels. Choose an endpoint distance
                # not equal to their distance before the relabelling.
                f=lambda z: Q(z,2**10)**3
                a=j*2**(10-depth)
                b=(j+1)*2**(10-depth)
                assert (intervals[a][0],intervals[b-1][1])==(L,R)
                jumps=[f(k+1)-f(k) for k in range(a,b)]
                assert sum(jumps)==f(b)-f(a)>0
                assert f(b)-f(a)<=(b-a)*max(jumps)
    print('PASS 6141 exact interval chains with nested end points, three shrink schedules, depth 10')
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def field():
    # x -> (p.x, (q+p.x * w).x) can be held fixed on a straight line.
    for k in range(1,65):
        p=(1,k,0,0)
        q=(k,0,1,0)
        w=(0,1,1,0)
        u=(Q(1,2*k),Q(1,5*k),Q(-3,7),0)
        r=dot(p,u)
        t=tuple(a+r*b for a,b in zip(q,w))
        v=(-k,1,(k*k-r)/(1+r),1)
        assert dot(v,p)==dot(v,t)==0
        def transcript(x):
            h=dot(p,x)
            return h,dot(q,x)+h*dot(w,x)
        x=tuple(a+b/Q(100*k*k) for a,b in zip(u,v))
        assert transcript(x)==transcript(u) and x[3]!=u[3]
    # A critical point with isolated zero fibre. A naive zero-path gradient
    # argument for nonlinear probes would generalize the linear test incorrectly.
    square=lambda x:sum(a*a for a in x)
    assert square((0,0))==0 and square((0,1))==square((0,-1))>0
    print('PASS 64 exact pairs for adaptive affine probes and the critical-point control')
if __name__=='__main__':
    code_check();trees();field()
