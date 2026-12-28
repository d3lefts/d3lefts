"""Exact checks of the disjoint-block law and its sufficient reading count."""
from fractions import Fraction
from itertools import combinations
from math import prod, comb
from functools import lru_cache

def schedule(p,marked):
    q=len(marked)//2
    assert len(marked)>=4 and len(set(marked))==len(marked)
    m=sorted(marked)
    def prefix(L):
        at={t:i for i,t in enumerate(L)}
        W={}
        for t in range(L[-1],-1,-1):
            active={i for i,x in enumerate(L) if x>=t}
            nextcols={W[u] for u in range(t+1,t+len(active))}
            c,=active-nextcols
            if t in at:assert at[t]==c
            W[t]=c
        return W
    W=prefix(m[:q])
    W.update({p-1-t:q-1-c for t,c in prefix([p-1-x for x in m[:-q-1:-1]]).items()})
    for c,(i,j) in enumerate(zip(m[:q],m[-q:])):
        assert W[i]==W[j]==c
        assert all(any(W.get(v)==c for v in range(a,a+q)) for a in range(p-q+1) if a<=i or a>j)
    if len(m)%2:assert m[q] not in W
    masks=[(i,j,{v for v in W if W[v]==c}) for c,(i,j) in enumerate(zip(m[:q],m[-q:]))]
    for t in range(p):
        price=sum(1 if t in S else 2 for i,j,S in masks)+int(len(m)%2 and t!=m[q])
        assert price>=len(m)-1
    return masks

def product_poly(X):
    g=[1]
    for x in X:
        g=[b-x*a for a,b in zip(g+[0],[0]+g)]
    return g
def value(f,t):
    s=0
    for c in reversed(f):s=s*t+c
    return s
def pair(p,X,i,j,S):
    # Choose linear coefficients by the window rule. Construct the
    # residual quadratic by ordinary Lagrange interpolation.
    q=len(X)-p
    g=product_poly(X)
    n=len(X)
    L={}
    for a in range(p-q+1):
        m=i+j+1-a
        y=(g[m] if 0<=m<=n else 0)*(int(a<=i)+int(a<=j)-1)
        if y:
            b=min(s for s in S if a<=s<a+q)
            L[b,b-a]=-y
    R=[Fraction(0)]*n
    def partial(t):
        A=[value(g[s+1:],t) for s in range(p)]
        return A[i]*A[j]+sum(c*A[s]*t**l for (s,l),c in L.items())
    for t in X:
        f=product_poly(x for x in X if x!=t)
        scale=Fraction(-partial(t),value(f,t))
        for a,b in enumerate(f):R[a]+=b*scale
    assert not any(R[2*q-1:])
    # Take each coefficient as a product of two available tail powers.
    Q=[(min(l,q-1),max(0,l-q+1),c) for l,c in enumerate(R) if c]
    def K(x,y):
        return x[i]*x[j]+sum(c*x[s]*y[l] for (s,l),c in L.items())+sum(c*y[a]*y[b] for a,b,c in Q)
    for t in X:
        A=[value(g[s+1:],t) for s in range(p)]
        Y=[t**a for a in range(q)]
        assert K(A,Y)==0
        for v in set(range(p))-S:
            A[v]+=1
            assert K(A,Y)==0
            A[v]-=1
    return 1

def bill(p,s):
    # A layer of clean degree s. For triples this assumes a good block.
    if s==2:return p
    if s==3:return p+3
    if s==4:return 2*p+3
    q=s//2
    return (s-q)*p+q*q

def cost(p,r,m):
    assert 1<=m<=r and r+m<=p*m
    a,b=divmod(r+m,m)
    sizes=[a+1]*b+[a]*(m-b)
    assert min(sizes)>=2 and max(sizes)<=p and sum(s-1 for s in sizes)==r
    pairs=sizes.count(2)
    if sizes==[3] and p>=6:return p+4
    return sum(bill(p,s) for s in sizes if s!=2)+(pairs//2)*(p+2)+(pairs%2)*p
def threshold(p,r):
    """Sufficiency from balanced layers. r = number of hidden edits plus one."""
    assert p>=3 and r>=1
    return max(cost(p,r,m) for m in range(1,r+1) if r+m<=p*m)
def check():
    checked=blocks=0
    for p in range(4,15):
        for s in range(4,p+1):
            for L in combinations(range(p),s):
                masks=schedule(p,L)
                checked+=1
                if p<=8:
                    for c,(i,j,S) in enumerate(masks):
                        n=p+s//2
                        for x in [-n//2,1]:
                            X=[v+c*(n+1) for v in range(x,x+n)]
                            blocks+=pair(p,X,i,j,S)
    print('schedules',checked,'individual quadratic lifts',blocks)
    total=0
    for p in range(3,61):
        for r in range(3,61):
            t=threshold(p,r)
            assert 4*t<=(3*p+4)*r
            total+=1
    print('envelopes',total)
    for p in (3,4,5,6,8,10,20):
        print('p',p,'costs for 1..8 edits',[threshold(p,r) for r in range(2,10)])
if __name__=='__main__':check()
