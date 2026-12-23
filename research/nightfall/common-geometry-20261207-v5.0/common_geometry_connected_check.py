"""Exact full connected one-loop Ward check, independent dart enumeration.
No numerical tolerances. h=-x^-3 on positive labels is the derivative of
an even smooth cutoff equal to 1/(2*x*x) for |x|>=1.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod, factorial
from functools import lru_cache

@lru_cache(None)
def dd(args):
    a=tuple(1/Q(x) for x in args)
    return (-1)**len(a)*prod(a)*sum(a[i]*a[j] for i in range(len(a)) for j in range(i,len(a)))
def h(*a):return dd(tuple(sorted(a)))
def P(a,b): return -1/h(a,b)
def cycles(p):
    rem=set(range(len(p))); out=[]
    while rem:
        i=min(rem); c=[]
        while i in rem: rem.remove(i); c.append(i); i=p[i]
        out.append(tuple(c))
    return out

def connected(s,a):
    seen={0}; todo=[0]
    while todo:
        i=todo.pop()
        for j in (s[i],a[i]):
            if j not in seen: seen.add(j); todo.append(j)
    return len(seen)==len(s)

def canon(s,a,root):
    # Root-preserving isomorphism invariant by ordered breadth-first traversal.
    order=[root]; num={root:0}
    for i in order:
        for j in (s[i],a[i]):
            if j not in num: num[j]=len(order);order.append(j)
    return tuple((num[s[i]],num[a[i]],i-2*sum(j<a[j] for j in range(len(a))) if a[i]==i else -1) for i in order)

@lru_cache(None)
def maps(n,L):
    seen=set(); out=[]
    for E in range(L,3*L+n-2):
        m=2*E+n; a=tuple([i^1 for i in range(2*E)]+list(range(2*E,m)))
        for s in permutations(range(m)):
            vs=cycles(s)
            if len(vs)!=E-L+1 or any(len(v)<3 for v in vs) or not connected(s,a):continue
            fs=cycles(tuple(s[a[i]] for i in range(m)))
            if len(fs)!=L+1:continue # planar
            b=next(f for f in fs if 2*E in f); q=b.index(2*E);b=b[q:]+b[:q]
            if tuple(i for i in b if i>=2*E)!=tuple(range(2*E,m)):continue
            key=canon(s,a,2*E)
            if key in seen:continue
            seen.add(key);out.append((s,a,vs,b,[f for f in fs if 2*E not in f],E))
    return out

def amp(g,labels,N):
    s,a,vs,b,ins,E=g; n=len(labels); vals={}; ext=-1
    # label j is the interval following external leg j+1, up to and including next external dart
    for i in b:
        vals[i]=labels[ext]
        if i>=2*E:ext=i-2*E
    total=Q(0)
    for k in product(range(1,N+1),repeat=len(ins)):
        for f,x in zip(ins,k):
            for i in f: vals[i]=x
        total+=prod(h(*(vals[i] for i in v)) for v in vs)*prod(P(vals[i],vals[i+1]) for i in range(0,2*E,2))
    return total

def A(labels,N): return sum(amp(g,labels,N) for g in maps(len(labels),1))
def dress(lab): return prod(-P(lab[i-1],lab[i]) for i in range(len(lab)))

def main():
    for n in (1,2,3): print('rooted planar single-boundary one-loop maps',n,len(maps(n,1)))
    tests=0
    for N in (2,3,4):
        for n in (1,2):
            for labels in product(range(1,N+1),repeat=n+1):
                x,y=labels[-2:]; z=labels[:-2]
                # boundary labels are intervals after old external legs; final interval split x,y.
                ax=A(z+(x,),N); ay=A(z+(y,),N); child=A(labels,N)
                # For n=1 both endpoint insertions contract to same old leg.
                left=z[-1] if z else y
                right=z[0] if z else x
                corr=P(left,y)*h(left,x,y)*ay+P(x,right)*h(x,y,right)*ax
                assert ax-ay==(x-y)*(child-corr),(N,labels,ax,ay,child,corr)
                assert dress(z+(x,))*ax-dress(z+(y,))*ay==(h(x)-h(y))*dress(labels)*child
                tests+=1
    N=2;x=1;y=2
    ax=A((x,),N);ay=A((y,),N);child=A((x,y),N)
    corr=P(y,y)*h(y,x,y)*ay+P(x,x)*h(x,y,x)*ax
    print('counterexample N=2 x=1 y=2: A1(x), A1(y), A2(x,y), endpoint correction:',ax,ay,child,corr)
    print('uncorrected residual:',ax-ay-(x-y)*child)
    assert corr>0
    print('exact corrected and externally dressed full-map parameter cases:',tests)
if __name__=='__main__':main()
