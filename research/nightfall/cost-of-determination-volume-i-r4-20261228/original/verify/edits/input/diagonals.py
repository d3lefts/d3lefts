"""Rational two-edit quartic test. Arbitrary integer grids with n>=2p+1.
All ranks and quotients use integers. Does not import the raw-plane code."""
from itertools import combinations
from math import gcd,comb
from functools import lru_cache

def push(B,v):
    v=dict(v)
    while v:
        j=min(v)
        t=gcd(*v.values())
        if v[j]<0:t=-t
        if t!=1:v={l:x//t for l,x in v.items()}
        if j not in B:
            B[j]=v
            return True
        w=B[j]
        x,y=w[j],v[j]
        z=gcd(x,y);x//=z;y//=z
        if x!=1:v={l:x*a for l,a in v.items()}
        for l,a in w.items():
            b=v.get(l,0)-y*a
            if b:v[l]=b
            else:v.pop(l,None)
    return False

def mul(A,B):
    v=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B):v[i+j]+=a*b
    return tuple(v)
def mon(i):return (0,)*i+(1,)
def test(p,X):
    X=tuple(X);n=len(X);k=n-p;K=k-1;h=2*K-n
    assert p>=4 and h>=-1 and len(set(X))==n
    g=(1,)
    for t in X:g=mul(g,(-t,1))
    A=[g[i+1:] for i in range(p)]
    @lru_cache(maxsize=None)
    def red(U,V):
        f=list(mul(U,V))
        while len(f)>n:
            y=f.pop()
            if y:
                start=len(f)-n
                for i,b in enumerate(g[:-1]):f[i+start]-=y*b
        return tuple(f)
    # Key a,i means t^i in the derivative discrepancy for clean axis a.
    def emit(v,a,i,x):
        if x:
            assert i>=0
            v[a,i]=v.get((a,i),0)+x
            if not v[a,i]:del v[a,i]
    # Restrict a symmetrized triple to (T,T,U), reduce T, apply dT-2dU.
    @lru_cache(maxsize=None)
    def triple(L,M,N):
        f={}
        for U,V,W in [(L,M,N),(M,N,L),(N,L,M)]:
            for i,x in enumerate(red(U,V)):
                if x:
                    for j,y in enumerate(W):
                        if y:f[i+j-1]=f.get(i+j-1,0)+(i-2*j)*x*y
        return tuple((i,x) for i,x in f.items() if x)
    def add(v,a,L,M,N,c):
        for i,x in triple(L,M,N):emit(v,a,i,c*x)
    # Complete the two pure patterns (2,2) and (3,1). Work in units
    # of 1/4 for the quartic jets and 1/2 for the cubic discrepancies.
    @lru_cache(maxsize=None)
    def jet(f):
        values=[]
        for t in X:
            a=b=c=0
            for r in reversed(f):a,b,c=t*a+r,t*b+a,t*c+2*b
            values.append((a,b,c))
        return values
    @lru_cache(maxsize=None)
    def contribution(F,G):
        # Jets after removing the doubly reduced polynomial, plus transpose
        return tuple((b*x+y*a-r*u-w*m,c*x+z*a-b*y-s*u-l*m+r*w)
            for (a,b,c),(x,y,z),(m,r,s),(u,w,l)
            in zip(jet(F),jet(G),jet(red(F,(1,))),jet(red(G,(1,)))))
    def inject(v,F,G,c):
        if not c:return
        for l,(x,y) in enumerate(contribution(F,G)):
            for j,t in enumerate((c*x,c*y)):
                key=(p+j,l)
                v[key]=v.get(key,0)+t
                if not v[key]:del v[key]
    @lru_cache(maxsize=None)
    def four(f):
        out={}
        for j in (1,2,3):
            L=(f[0],f[j]);R=tuple(f[i] for i in (1,2,3) if i!=j)
            u,w=mul(*L),mul(*R)
            # Each low slot contributes through removal of the cubic remainder.
            inject(out,u,w,1)
            inject(out,u,red(*R),-sum(len(a)>k for a in L))
            inject(out,w,red(*L),-sum(len(a)>k for a in R))
        return out
    def add4(v,f,c):
        for key,y in four(f).items():
            v[key]=v.get(key,0)+c*y
            if not v[key]:del v[key]
    def split(v,a,b,f):
        for j,y in enumerate(f):
            if not y:continue
            i=j//2
            assert j-i<=K
            add4(v,(A[a],A[b],mon(i),mon(j-i)),y)
            add(v,a,A[b],mon(i),mon(j-i),y)
            add(v,b,A[a],mon(i),mon(j-i),y)
    def maincol(S,tail=None):
        # Half the actual residual on (T,T,U). Off-diagonal D_ab is
        # twice the product of remaining slots. Its split uses both orders.
        v={}
        add4(v,tuple(A[a] for a in S)+(() if tail is None else (tail,)),1)
        for a in S:
            U=[A[b] for b in S if b!=a]
            if tail is not None:U.append(tail)
            add(v,a,*U,1)
        for a,b in combinations(S,2):
            U=[A[c] for c in S if c not in (a,b)]
            if tail is not None:U.append(tail)
            split(v,a,b,[-x for x in red(*U)])
        assert all(i<=3*K-2 for a,i in v)
        return v
    B={}
    for a in range(p):
        for j in range(h+1):
            for l in range(k):
                v={}
                for i,y in enumerate(g):emit(v,a,i+j+l-1,(i+j-2*l)*y)
                inject(v,mul(g,mon(j)),mul(A[a],mon(l)),-1)
                push(B,v)
    for j in range(h+1):
        for l in range(2*K+1):
            v={}
            inject(v,mul(g,mon(j)),mon(l),1)
            push(B,v)
    for a,b in combinations(range(p),2):
        for j in range(h+1):
            v={}
            split(v,a,b,mul(mon(j),g))
            push(B,v)
        if h<=0:
            for i,j in combinations(range(k),2):
                if j-i<2: continue
                v={}
                add4(v,(A[a],A[b],mon(i),mon(j)),1)
                add4(v,(A[a],A[b],mon(i+1),mon(j-1)),-1)
                for z,w in ((a,b),(b,a)):
                    add(v,z,A[w],mon(i),mon(j),1)
                    add(v,z,A[w],mon(i+1),mon(j-1),-1)
                push(B,v)
    pairrank=len(B)
    for S in combinations(range(p),3):
        for l in range(k):push(B,maincol(S,mon(l)))
    rank=len(B)
    pivots=[S for S in combinations(range(p),4) if push(B,maincol(S))]
    return pairrank,rank,len(B),len(pivots),pivots
if __name__=='__main__':
    for p in range(4,7):
        for n in range(2*p+1,2*p+4):
            for start in (1,0):
                X=tuple(range(start,start+n))
                a,b,c,d,P=test(p,X)
                print(p,n,start,a,b,c,d,P[:4],flush=True)
                if n==2*p+3:assert d==0

