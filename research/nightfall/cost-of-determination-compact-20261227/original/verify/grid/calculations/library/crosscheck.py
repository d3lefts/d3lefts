"""Separate finite controls for the tasks, phase and price identities. No grid imports."""
from itertools import product,combinations
from collections import Counter
from math import prod
from fractions import Fraction
if not __debug__: raise RuntimeError('Assertions required')
def adjoin(S,x):return S.union(v^x for v in S)
def bases(n):
    seen={frozenset([0]):()}
    for x in range(1,1<<n):
        for C,B in list(seen.items()):
            if x not in C:seen.setdefault(adjoin(C,x),B+(x,))
    return [B for B in seen.values() if B]
def words(B):
    X=[0]
    for b in B:X.extend([v^b for v in X])
    return X
def sign(x,y):return 1-2*((x&y).bit_count()&1)
def profile(B):
    # Number of independent new directions at each cutoff, by row elimination
    E={};r=Counter()
    for x in sorted(words(B),key=int.bit_count):
        w=x.bit_count()
        while x:
            a=x.bit_length()
            if a in E:x^=E[a]
            else:E[a]=x;r[w]+=1;break
    assert sum(r.values())==len(B)
    return r
def pair(x,y):return sum(y<<(4*i) for i in range(4) if x>>i&1)
def matrices(X,f,S):
    # unnormalized reduced density matrices in the computational basis
    ans=Counter()
    for i,a in enumerate(X):
        for j,b in enumerate(X):
            if not (a^b)&~S:ans[a&S,b&S]+=sign(i^j,f)
    return ans
C=bases(4);ct=0
for B in C:
    X=words(B);h=profile(B)
    tab=[matrices(X,0,S) for S in range(16)]
    for k in range(5):
        obs=[S for S in range(16) if S.bit_count()<=k]
        invisible=[f for f in range(len(X)) if all(matrices(X,f,S)==tab[S] for S in obs)]
        robust=[f for f in range(len(X)) if all(len({(v&~S,sign(i,f)) for i,v in enumerate(X)})==len({v&~S for v in X}) for S in obs)]
        assert invisible==robust and len(invisible)==2**sum(m for j,m in h.items() if j>k)
        ct+=1
    for D in C:
        t=Counter()
        for i,x in h.items():
            for j,y in profile(D).items():t[i*j]+=x*y
        assert t==profile([pair(b,d) for b in B for d in D])
print('PASS',len(C),'nonzero binary length-four subspaces,',ct,'phase/deletion comparisons,',len(C)**2,'tensor profiles')
# Exhaustive incidence checks independent of the grid.
def brute(family):
    n=sum(family);m=max(family)
    N=prod(family)
    sets=[]
    for i,k in enumerate(family):
        for j in range(k):
            sets.append({x for x in range(N) if ((x//prod(family[:i]))%k)==j})
    pairs=[frozenset(product(A,B)) for A,B in product(sets,repeat=2)]
    demands=list(product(range(N),repeat=2))
    ans=[0]+[n*n+1]*len(family)**2
    for mask in range(1<<len(pairs)):
        q=min(sum(mask>>i&1 for i,S in enumerate(pairs) if d in S) for d in demands)
        ans[q]=min(ans[q],mask.bit_count())
    for j in range(len(ans)-2,0,-1):ans[j]=min(ans[j],ans[j+1])
    p=sorted(a*b for a,b in product(family,repeat=2))
    assert ans==[sum(p[:i]) for i in range(len(p)+1)]
for f in [(1,2),(1,3),(1,1,2),(2,2)]:brute(f)
print('PASS 4 additional families, each checked against all two-factor purchases')
# Enclosure by elementary monotonic interval arithmetic. All endpoints rational.
# For x>=1 use log x = 2 atanh((x-1)/(x+1)) with a geometric tail.
F=Fraction
def log1(x):
    assert x>=1
    z=(x-1)/(x+1);N=72
    s=2*sum(z**(2*i+1)/(2*i+1) for i in range(N))
    return s,s+2*z**(2*N+1)/((2*N+1)*(1-z*z))
def exp1(x):
    assert 0<=x<=2
    t=s=F(1)
    for i in range(1,33):
        t=t*x/i;s+=t
    return s,s+t*x/33/(1-x/34)
def rd(bounds):
    d=10**19
    return F((bounds[0]*d)//1,d),F(-((-bounds[1]*d)//1),d)
l,u=rd(log1(F(25,4)));m,n=rd(log1(F(11,4)))
a,b=rd((l/n-1,u/m-1))
x,y=rd(log1(F(3)))
v=rd(exp1(y/a))[1];w=rd(exp1(x/b))[0]
t=rd(log1(1+F(7,4)/v))[0];z=rd(log1(1+F(7,4)/w))[1]
lower=rd(exp1(a*t))[0];upper=rd(exp1(b*z))[1]
assert F('1.3534614229')<lower<=upper<F('1.3534614230')
print('PASS rational enclosure for the grid base',lower,upper)

