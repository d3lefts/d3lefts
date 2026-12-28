"""Every increase in demand. Exhaust all inclusion-minimal families on at most five labels,
solve both prices and both shortest proofs directly, and compare with the finite bounds.
Then test the exact count for several short rows against every admissible subfamily.
Neither part uses the construction, exterior algebra or an asymptotic estimate.
The construction is solved separately at every feasible size up to ten labels."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np

def up(a,b): return -(-a//b)
def lower(n,q,d,k):
    v,a=n-q+1,k-q+1
    return max(Q(comb(v,a)-comb(v-r,a),1+up(a,d+1-r)) for r in range(1,d+1))
def upper(n,q,d,k):
    return Q(comb(n-q+1,k-q+1),1+up(k-q+1,q+d))

def antichains(n):
    U=sorted(range(1,1<<n),key=lambda x:(x.bit_count(),x))
    clash=[sum(1<<j for j,y in enumerate(U) if y&x in(x,y)) for x in U]
    def go(i,free,rows):
        if rows: yield rows
        for j in range(i,len(U)):
            if free>>j&1: yield from go(j+1,free&~clash[j],rows+(U[j],))
    yield from go(0,(1<<len(U))-1,())

@lru_cache(None)
def cover(masks,full):
    masks=[m for m in masks if m]
    for s in range(1,len(masks)+1):
        for c in combinations(masks,s):
            z=0
            for m in c: z|=m
            if z==full: return s
    raise AssertionError

families=pairs=0; best={}; short={}
for n in range(2,6):
    layers=[[x for x in range(1<<n) if x.bit_count()==k] for k in range(n+1)]
    for E in antichains(n):
        size=min(e.bit_count() for e in E)
        if size<2: continue
        families+=1
        C=[0]*(size+1); H=[0]*(size+1)
        for u in range(1,size+1):
            C[u]=next(k for k in range(n+1) if any(all((x&e).bit_count()>=u for e in E) for x in layers[k]))
            L=layers[C[u]-1]
            H[u]=cover(tuple(sorted(sum(1<<i for i,x in enumerate(L) if (x&e).bit_count()<u) for e in E)),(1<<len(L))-1)
        for q in range(1,size):
            for p in range(q+1,size+1):
                pairs+=1
                key=(n,q,p-q,C[q]-1)
                best[key]=max(best.get(key,Q(0)),Q(H[q],H[p]))
        for p in range(2,size+1):
            for k in range(1,C[p]-p+1):
                t=sum(all(x&e for e in E) for x in layers[k])
                short[n,p,k]=max(short.get((n,p,k),Q(0)),Q(t,len(E)))
for (n,q,d,k),x in best.items():
    assert lower(n,q,d,k)<=x<=upper(n,q,d,k),(n,q,d,k,x)
    if q==1 and k: assert short[n,1+d,k]<=x<=short[n,1+d,k]+1,(n,d,k,x)
    if k>=q: assert x<=Q(comb(n-q+1,(n-q+1)//2),2)
sharp=sum(x==upper(*k) for k,x in best.items() if k[3]>=k[1])
print("families",families,"demand pairs",pairs,"parameter sets",len(best))
print("finite bounds hold in every set; upper bound attained in",sharp,"of",sum(k[3]>=k[1] for k in best),"sets with K>=q")
# Control: charging d rather than q+d labels to a row must fail somewhere.
bad=sorted(k for k,x in best.items() if x>Q(comb(k[0]-k[1]+1,k[3]-k[1]+1),1+up(k[3]-k[1]+1,k[2])))
print("control: understated row capacity violated at",len(bad),"sets, first",bad[0])

def several(n,k,q,most):
    """Largest private system inside each collection, by closure over all subcollections."""
    a=k-q+1
    S=[x for x in range(1<<n) if x.bit_count()==k]
    fam=np.arange(1<<len(S),dtype=np.uint32)
    ok=np.ones(len(fam),bool)
    for i,s in enumerate(S):
        priv=np.zeros(len(fam),bool)
        for w in (x for x in range(1<<n) if x.bit_count()==a and x&s==x):
            others=sum(1<<j for j,y in enumerate(S) if j!=i and w&y==w)
            priv|=(fam&np.uint32(others))==0
        ok&=priv|((fam>>np.uint32(i))&1==0)
    top=np.where(ok,np.bitwise_count(fam),0).astype(np.uint8)
    for i in range(len(S)):
        z=top.reshape(-1,2,1<<i); np.maximum(z[:,1],z[:,0],out=z[:,1])
    A=(1<<(q-1))-1
    rows=[x for x in range(1<<n) if x&A==A and x!=A]
    W=[x for x in range(1<<n) if x.bit_count()==a and not x&A]
    done=0
    for m in range(1,most+1):
        for F in combinations(rows,m):
            g=sum(1<<j for j,x in enumerate(S) if all((x&e).bit_count()>=q for e in F))
            assert top[g]==sum(all(w&e for e in F) for w in W),(n,k,q,F)
            done+=1
    return done
cells=[(5,3,2,4),(5,2,1,3),(5,4,3,7),(6,3,2,3),(6,4,2,3),(6,4,3,4),(6,5,3,4)]
print("collections of short rows",sum(several(*c) for c in cells),"private count equals transversal count")

def construction(n,q,d,r,k):
    """Solve both prices of the explicit family and test every private purchase."""
    a,h,t=k-q+1,d+1-r,q-1+r
    m=1+up(a,h); L=list(range(t,t+a+h)); mask=lambda c:sum(1<<i for i in c)
    P=[L[i*h:(i+1)*h] for i in range(m)]
    F=[mask(range(t))|mask(x if len(x)==h else L[-h:]) for x in P]
    A=mask(range(q-1)); full=(1<<n)-1
    W=[w for w in map(mask,combinations(range(q-1,n),a)) if all(w&f for f in F)]
    rows=F+[full^w for w in W]
    passes=lambda S,E,u:all((S&e).bit_count()>=u for e in E)
    some=lambda j,E,u:any(passes(mask(c),E,u) for c in combinations(range(n),j))
    assert len(set(F))==m and min(e.bit_count() for e in rows)>=q+d
    assert some(k+1,rows,q) and not some(k,rows,q)
    assert some(k+1+d,rows,q+d) and not some(k+d,F,q+d)
    for w in W: assert passes(A|w,F,q) and sum(((A|w)&(full^x)).bit_count()<q for x in W)==1
    assert Q(len(W),m)<=upper(n,q,d,k)
    v=n-q+1; assert len(W)>=comb(v,a)-comb(v-r,a)
tested=0
for n in range(3,11):
    for q in range(1,n):
        for d in range(1,n-q+1):
            for k in range(q,n-d):
                for r in range(1,d+1): construction(n,q,d,r,k); tested+=1
print("explicit family solved at all",tested,"feasible parameter choices up to ten labels")

def ratio(x,y): return format(float(Q(x)/Q(y)),'.4f')
def centre(n): return comb(n,n//2)
def stay(d): return max(Q((d+1-r)*(2**r-1),2**r) for r in range(1,min(d,d.bit_length()+2)+1))
print("bounds divided by the stated law (q, N, increase, lower, upper)")
for n in (1000,10000,100000):
    d=int(n**.5); r=d.bit_length()
    for q in (1,3):
        v=n-q+1; k=v//2+q-1; a=k-q+1
        law=Q(4*stay(d)*centre(n),n*2**q)
        lo=Q(comb(v,a)-comb(v-r,a),1+up(a,d+1-r))
        print(q,n,d,ratio(lo,law),ratio(upper(n,q,d,k),law))
for n in (1000,10000):
    for d,m in ((3*n//10,3),(n//5,4),(3*n//25,6)):
        k=n//2; r=20
        lo=Q(comb(n,k)-comb(n-r,k),1+up(k,d+1-r)); law=Q(centre(n),m)
        print(1,n,d,ratio(lo,law),ratio(upper(n,1,d,k),law))
