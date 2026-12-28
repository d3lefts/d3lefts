"""Evaluate an actual two-edit polynomial lift on a supplied rational grid.
Use certificate(p, nodes, exponents) to get a callable taking the readings.
Standard Python, no solver or external dependency. Do not pass binary floats.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets, permutations
from collections import Counter
from functools import lru_cache
from math import prod, factorial, comb
from pathlib import Path

def exact(v):
    if isinstance(v,float):raise TypeError("Use rational strings or integers")
    return F(v)

def polynomial(roots):
    c=[1]
    for t in roots:
        c=[a-t*b for a,b in zip([0]+c,c+[0])]
    return c

@lru_cache(None)
def interp(X):
    A=[]
    for t in X:
        other=tuple(v for v in X if v!=t)
        den=prod(t-v for v in other)
        A.append([F(r,den) for r in polynomial(other)])
    def interpolate(z):
        return tuple(sum(x*c for x,c in zip(z,col)) for col in zip(*A))
    return interpolate

def solve(rows):
    # Linear equations supplied as augmented rows. Free columns are set to zero.
    piv={}
    for row in rows:
        a={j:F(v) for j,v in enumerate(row) if v}
        n=len(row)-1
        while a:
            i=min(a)
            if i==n:raise ValueError('inconsistent system')
            r=a[i]
            if i not in piv:
                piv[i]={k:v/r for k,v in a.items()}
                break
            for k,v in piv[i].items():
                c=a.get(k,0)-r*v
                if c:a[k]=c
                elif k in a:del a[k]
    x=[F(0)]*n
    for i in sorted(piv,reverse=True):
        x[i]=sum((-v*x[k] for k,v in piv[i].items() if i<k<n),piv[i].get(n,F(0)))
    return x

def mono(x,I):
    return prod(x[j] for j in I)

@lru_cache(None)
def one(p,X,I):
    # All correction monomials containing a tail slot. Use raw high coefficients.
    d=len(I);n=len(X)
    M=[J for J in multisets(range(n),d) if J[-1]>=p and all(J.count(i)<=d-2 for i in range(p))]
    def constraints():
        for t in X:
            v=polynomial(u for u in X if u!=t)
            for h in range(d-1):
                for s in range(p if h else 1):
                    def coeff(J):
                        r=J.count(s)
                        return comb(r,h)*v[s]**(r-h)*prod(v[j] for j in J if j!=s) if r>=h else 0
                    yield [coeff(J) for J in M]+[-coeff(I)]
    terms=[(J,h) for J,h in zip(M,solve(constraints())) if h]+[(I,F(1))]
    L=interp(X)
    def apply(z):
        x=L(z)
        return sum(a*mono(x,J) for J,a in terms)
    return apply

def table(X,I):
    c=polynomial(X)[::-1]
    rows=Counter()
    path=Path(__file__).resolve().parent/'lifts'/(''.join(map(str,I))+'.txt')
    for line in path.read_text().splitlines():
        ind,m,k=line.split()
        rows[tuple(map(int,ind))]+=int(k)*prod(c[int(h,16)] for h in m if h!='-')
    return {j:v for j,v in rows.items() if v}

def tensor(X,I):
    data=table(X,I)
    L=interp(X)
    def weight(J):return factorial(len(J))//prod(factorial(k) for k in Counter(J).values())
    norm=data[I]*weight(I)
    A=[(J,F(v*weight(J),norm)) for J,v in data.items()]
    def apply(z):
        x=L(z)
        return sum(v*mono(x,J) for J,v in A)
    return apply

def alternating(X,I):
    data=table(X,I)
    L=interp(X)
    signs=[(s,(-1)**sum(i>j for i,j in combinations(s,2))) for s in permutations(range(4))]
    def apply(z):
        A=[L(tuple(x*t**i for x,t in zip(z,X))) for i in range(4)]
        return sum(h*sum(v*prod(A[i][J[s[i]]] for i in range(4)) for s,v in signs) for J,h in data.items())
    return apply

def restrict(z,S):
    return tuple(z[i] for i in S)

@lru_cache(None)
def paired(X,ij):
    # Page 8. Unknowns are the six raw coefficients on each triple of the pool.
    chosen={}
    for r,t in enumerate(X):
        if t:chosen.setdefault(t*t,r)
    triples=list(combinations(list(chosen.values())[:5],3))
    cols=[(B,i,j) for B in triples for i,j in multisets(B,2)]
    def constraints():
        for B in triples:
            for s in range(4):
                yield [(X[i]*X[j])**s if C==B else 0 for C,i,j in cols]+[0]
        for a,b in multisets(range(4),2):
            yield [X[i]**a*X[j]**b+(X[i]**b*X[j]**a if a!=b else 0) for B,i,j in cols]+[int((a,b)==ij)]
    weights=solve(constraints())
    out={}
    for (B,i,j),w in zip(cols,weights):
        if w:out.setdefault(B,[]).append((w,i,j))
    return out

def minimal(p,X,I):
    n=len(X)
    if p==3:
        if I!=(0,0,0,1,1,1):return tensor(X,I)
        if 0 not in X:
            op=tensor(tuple(1/t for t in X),(1,1,1,2,2,2))
            return lambda z:op(tuple(v/t**2 for v,t in zip(z,X)))
        k=X.index(0)
        a,b=[i for i in range(n) if i!=k][:2]
        def pair(i):
            S=tuple(j for j in range(n) if j not in (k,i))
            op=one(3,restrict(X,S),(0,0,1,1))
            return lambda z:z[k]*(z[i]-z[k])/X[i]*op(restrict(z,S))
        A,B=pair(a),pair(b)
        return lambda z:(X[b]*A(z)-X[a]*B(z))/(X[b]-X[a])
    if len(I)==4:return alternating(X,I)
    if len(I)==6:
        i,j=sorted(set(I))
        op=one(4,X[:6],(i,i,j,j));L=interp(X[6:])
        return lambda z:op(z[:6])*mono(L(z[6:]),(i,j))
    ij=tuple(i for i in range(4) if I.count(i)==2)
    J=tuple(sorted(set(I)))
    terms=[]
    for B,data in paired(X,ij).items():
        S=tuple(i for i in range(n) if i not in B)
        terms.append((S,one(4,restrict(X,S),J),data))
    return lambda z:sum(op(restrict(z,S))*sum(w*z[i]*z[j] for w,i,j in data) for S,op,data in terms)

def certificate(p,nodes,exponents):
    """Return a callable for a target monomial from D_3, in the supplied node order."""
    X=tuple(map(exact,nodes))
    alpha=tuple(exponents)
    if p not in (3,4) or len(alpha)!=p or any(type(a)!=int or a<0 for a in alpha):
        raise ValueError('use p=3 or 4 and p nonnegative integer exponents')
    n={3:7,4:10}[p]
    if len(X)<n or len(set(X))!=len(X):raise ValueError('too few distinct nodes or repeated node')
    if sum(alpha)-max(alpha)<3:raise ValueError('target fails the differential bound')
    for d in (4,5,6):
        for I in multisets(range(p),d):
            if all(I.count(i)<=min(alpha[i],d-3) for i in range(p)):
                op=minimal(p,X[:n],I)
                rest=tuple(i for i in range(p) for _ in range(alpha[i]-I.count(i)))
                L=interp(X[:p])
                def apply(readings):
                    z=tuple(map(exact,readings))
                    if len(z)!=len(X):raise ValueError('wrong reading count')
                    return op(z[:n])*mono(L(z[:p]),rest)
                return apply
    raise ValueError('missing generator')

