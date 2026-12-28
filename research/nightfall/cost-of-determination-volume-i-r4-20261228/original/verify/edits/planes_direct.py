"""Cross-check specialized certificates in ordinary reading coordinates.
No polynomial quotient or symbolic verifier is imported. Exact arithmetic only.
"""
from itertools import combinations, combinations_with_replacement, permutations
from math import prod, factorial, comb
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parent/'lifts'

def polynomial(roots):
    h=[1]
    for t in roots:
        new=[0]*(len(h)+1)
        for j,v in enumerate(h):
            new[j+1]+=v
            new[j]-=v*t
        h=new
    return h

def values(name,X):
    # Independent expansion of the coefficient strings by ordinary multiplication.
    c=polynomial(X)[::-1]
    A=Counter()
    for line in (ROOT/(name+'.txt')).read_text().splitlines():
        I,M,h=line.split()
        A[tuple(map(int,I))]+=int(h)*prod(c[int(a,16)] for a in M if a!='-')
    return {i:v for i,v in A.items() if v}

def signs(n):
    for p in permutations(range(n)):
        yield p, (-1)**sum(i>j for i,j in combinations(p,2))

def det(A):
    return sum(v*prod(A[i][j] for i,j in enumerate(P)) for P,v in signs(len(A)))

def columns(X):
    # interpolation columns for scaled coordinate unit vectors
    A=[polynomial([s for s in X if s!=t]) for t in X]
    for t,row in zip(X,A):
        for u in X:
            assert sum(v*u**i for i,v in enumerate(row))==(prod(t-s for s in X if s!=t) if t==u else 0)
    return A

def four(X):
    n=len(X); A=columns(X); O=values('0123',X)
    # Raw square-free coefficient, normalized by translating back to unit readings.
    raw={}
    for E in combinations(range(n),4):
        h=sum(c*det([[A[i][j] for j in I] for i in E]) for I,c in O.items())
        d=prod(X[j]-X[i] for i,j in combinations(E,2))
        f=prod(prod(X[i]-t for t in X if t!=X[i]) for i in E)
        from fractions import Fraction
        raw[E]=Fraction(h*d,f)
    def clean(x):
        z=[sum(t**i*v for i,v in enumerate(x)) for t in X]
        return sum(v*prod(z[i] for i in E) for E,v in raw.items())
    # A multiaffine quartic vanishes iff every coefficient after inserting
    # 0, 1 or 2 marked fault slots vanishes on each axis.
    cnt=0
    for s in range(4):
        for k in range(3):
            for R in combinations(range(n),k):
                val=sum(c*prod(X[i]**s for i in E if i not in R) for E,c in raw.items() if set(R)<=set(E))
                assert not val
                cnt+=1
    for v in combinations_with_replacement(range(4),4):
        x=[v.count(i) for i in range(4)]
        assert clean(x)==prod(x)
    print('p4',X,'clean',comb(7,4),'vanishing',cnt)

def three(X,names):
    A=columns(X)
    for name in names:
        d=len(name); tensor=values(name,X)
        def weight(I):
            return factorial(d)//prod(factorial(j) for j in Counter(I).values())
        data=[(I,c*weight(I)) for I,c in tensor.items()]
        def poly(x):
            if d==5:return sum(h*x[a]*x[b]*x[c]*x[e]*x[f] for (a,b,c,e,f),h in data)
            return sum(h*x[a]*x[b]*x[c]*x[e]*x[f]*x[g] for (a,b,c,e,f,g),h in data)
        T=tuple(map(int,name))
        h=tensor[T]*weight(T)
        assert h!=0
        points=[tuple(v.count(i) for i in range(3)) for v in combinations_with_replacement(range(3),d)]
        for x in points:
            assert poly(x+(0,)*4)==h*prod(x[j] for j in T)
        cnt=0
        for s in range(3):
            for U,V in combinations(A,2):
                for a,b,c in points:
                    x=[b*u+c*v for u,v in zip(U,V)]
                    x[s]+=a
                    assert poly(x)==0,(X,name,s,a,b,c)
                    cnt+=1
        print('p3',X,name,'clean',len(points),'vanishing',cnt)
if __name__=='__main__':
    import sys
    names=('00112','00122','01122','111222','000222')
    if len(sys.argv)>1:names=tuple(sys.argv[1:])
    for X in [tuple(range(-5,5)),(0,1,2,4,8,16,32,64,128,256),(-55,-14,-10,-2,3,7,13,26,27,40)]:
        four(X)
    for X in [tuple(range(-3,4)),(0,1,2,4,8,16,32),(-55,-14,-10,-2,3,7,13)]:
        three(X,names)

