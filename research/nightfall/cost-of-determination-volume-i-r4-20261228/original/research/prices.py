"""Finite controls for the price and completeness claims, using bits for purchases.
The infinite scalar assertions have analytic proofs. No simulation certifies them.
"""
from itertools import combinations,product
from fractions import Fraction as F
from functools import lru_cache
def sums(w):
    return [sum(c for i,c in enumerate(w)if x>>i&1) for x in range(2**len(w))]
def upward(n):
    N=1<<n
    for u in range(1,1<<N):
        if u>>(N-1)==0:continue
        P=frozenset(x for x in range(N) if u>>x&1)
        if all((x|1<<i) in P for x in P for i in range(n)):yield P
def compare(n):
    Fs=list(upward(n))
    weights=[sums(w) for w in product((1,n+1),repeat=n)]
    profiles={P:tuple(min(w[x] for x in P)for w in weights) for P in Fs}
    assert len(set(profiles.values()))==len(Fs)
    num=0
    for Q in Fs:
        for P in Fs:
            if not P<=Q:continue
            num+=1
            assert (P==Q)==(profiles[P]==profiles[Q])
            for x in Q-P:
                w=sums([1 if x>>i&1 else n+1 for i in range(n)])
                assert min(w[y] for y in P)>w[x]
    print('labels, nonempty upsets, nested pairs',n,len(Fs),num)
for n in range(1,5):compare(n)
D=lambda n,E,q:{i for i in range(2**n)if all((i&e).bit_count()>=q for e in E)}
def buy(Fm,w):
    costs=sums(w)
    return min(costs[x] for x in Fm)
ab,bc,cd=3,6,12
Q=D(4,[ab,cd],1);P=D(4,[ab,bc,cd],1)
assert Q-P=={9}
for w,c,h in [((1,1,1,1),2,2),((1,4,4,1),5,2),((0,1,1,0),1,0)]:
    assert (buy(P,w),buy(Q,w))==(c,h)
assert [buy(D(4,E,1),(1,4,4,1))for E in combinations([ab,bc,cd],2)]==[4,2,4]
A=31;B=3+32+64+128;C=511-1-4-8
rows=[A,B]+[511^x for x in range(512) if x.bit_count()==3 and x&A and x&B]
for q,(k,h,y) in [(1,(4,1,380)),(5,(8,8,2))]:
    P=D(9,rows,q);Q=D(9,[A,C],q)
    assert (buy(P,[1]*9),buy(Q,[1]*9),len(P))==(k,h,y)
    assert P<Q
    if q==5:
        assert Q-P=={511^(1<<j)for j in (5,6,7)}
        w=[0]*9;w[7]=1
        assert buy(P,w)-buy(Q,w)==1
        assert (511^128)^(1+2+32+64)==284
    print('nine-label menu',q,k,h,len(Q-P))
def game(n,P,Q):
    # Independent primal and dual feasible vectors on a denominator-12 lattice.
    # For a given falsely approved S, maximize min cost of the new labels.
    # Bound it above by mixing repairs to minimize the maximum marginal.
    def vectors(m,b):
        if m==1:yield (b,);return
        for i in range(b+1):
            for tail in vectors(m-1,b-i):yield (i,*tail)
    primal=max(buy(P,w)-buy(Q,w) for w in vectors(n,12))
    upper=0
    for x in Q-P:
        R=set(y&~x for y in P)
        R=[u for u in R if all(u&v!=v for v in R if u!=v)]
        bound=min(max(sum(c for c,b in zip(p,R) if b>>i&1) for i in range(n)) for p in vectors(len(R),12))
        upper=max(upper,bound)
    assert primal==upper
    return F(primal,12)
Fs=list(upward(3))
assert {game(3,P,Q) for Q in Fs for P in Fs if P<=Q}=={F(0),F(1,3),F(1,2),F(2,3),F(1)}
assert game(4,D(4,[ab,bc,cd],1),D(4,[ab,cd],1))==F(1,2)
assert buy({1,2},[1,1])==buy({1,2,3},[1,1])
assert all(buy({1,2},w)==buy({1,2,3},w) for w in product(range(10),repeat=2))
print('Exact primal and dual witnesses on every three-label nested pair and on the path')
print('Negative control: adding the union to a nonmonotone family can be price-invisible')
