"""Literal regions, three roles and unequal prices. Standard library only."""
from collections import Counter
from itertools import combinations, product, permutations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("assertions required")

lines=tuple(combinations(range(3),2))
whole=frozenset(product(range(3),repeat=2))
targets=[whole.difference(enumerate(p)) for p in permutations(range(3))]
U=[frozenset(x) for k in range(10) for x in combinations(sorted(whole),k)
   if all(not t.issubset(x) for t in targets)]
rect=[frozenset(product(i,j)) for i,j in product(lines,repeat=2)]
patterns={x:sum(1<<i for i,r in enumerate(rect) if r<=x) for x in U}
assert len(U)==478
counts=Counter(patterns.values())
assert counts[0]==328
assert Counter((t.bit_count(),n) for t,n in counts.items())=={(0,328):1,(1,14):9,(3,4):6}
assert all(sum(r<=S for S in U)==22 for r in rect)
print('PASS 478 literal menus of size one, pattern multiplicities 328, 9 x 14, 6 x 4')

def cover(triple,noisy):
    out=0
    for S in triple:
        m=patterns[S]
        if not noisy or m.bit_count()==3:out |= m
    return out==511

for noisy in (False,True):
    # Exhaust all 478 choose 2 pairs. At three reports, cardinality
    # rules out any block covering fewer than three of nine requirements.
    assert all(not cover(pair,noisy) for pair in combinations(U,2))
    candidates=[S for S in U if patterns[S].bit_count()==3]
    triples=[set(t) for t in combinations(candidates,3) if cover(t,noisy)]
    assert len(triples)==128
    assert len(set.intersection(*triples))==0
    assert len(set.union(*triples))==24
    assert len(set(U).difference(*triples))==454
    assert len({tuple(sorted(patterns[S] for S in t)) for t in triples})==2
print('PASS both regimes, two shapes, 128 optimal triples and 0 required, 24 optional, 454 unused')
# Price units in the note are illustrative. Include tariffs where the
# exact-data optimum mixes single rectangles and strips.
ordered=[7,56,448,73,146,292]+[1<<i for i in range(9)]
assert set(ordered)==set(counts)-{0}
cases=[[1]*15,[4]*6+[1]*9,[1,7,8,3,8,10]+[1]*9,[5,9,3,4,7,9,3,1,2,4,6,1,2,8,6]]
cases.extend([[(37*i+11*j+i*j+3*j*j)%17+1 for i in range(15)] for j in range(12)])
# Direct search verifies the cut formula, with no flow library.
def enumerate_ok():
    for bits in range(1<<15):
        idx=[i for i in range(15) if bits>>i&1]
        total=strips=0
        for i in idx:
            total |= ordered[i]
            if i<6: strips |= ordered[i]
        if total==511:
            yield idx,strips==511
families=list(enumerate_ok())
def cut(t,side):
    # Six internal vertices, 0 on the source side, 1 on the sink side.
    edges=[(6,i,t[i]) for i in range(3)]+[(3+i,7,t[3+i]) for i in range(3)]
    edges += [(i,3+j,t[6+3*i+j]) for i,j in product(range(3),repeat=2)]
    side=side+(0,1)
    return sum(cost for u,v,cost in edges if not side[u] and side[v])
for n,t in enumerate(cases):
    direct=min(sum(t[i] for i in idx) for idx,_ in families)
    robust=min(sum(t[i] for i in idx) for idx,ok in families if ok)
    assert direct==min(cut(t,s) for s in product(range(2),repeat=6))
    assert robust==min(sum(t[:3]),sum(t[3:6]))
    if n==0:assert (direct,robust)==(3,3)
    if n==1:assert (direct,robust)==(9,12)
    if n==2:assert direct<min(robust,sum(t[6:]))
print('PASS all 32768 type selections at 16 price schedules vs 64 cuts and parallel-family formula')
# Cross-check the actual local sign-law distances for the nine perturbations.
# No rounding. Each signed histogram below is stored in integer units.
from math import lcm
strings=range(512)
def bits(S):
    return sum(1<<(3*i+j) for i,j in S)
def sign(x,b):
    return 1-2*((x&b).bit_count()%2)
rr=[sum(sign(s,bits(u)) for u in rect) for s in strings]
vv=[sum(sign(s,bits(u)) for u in targets) for s in strings]
masks=[(bits(S),patterns[S]) for S in U]
for eps in (Q(0),Q(1,6),Q(3,10)):
    h=8*eps/3
    d=Q(8,9)+4*eps/3
    lam=min(2*eps/3,(1-3*eps)/2) if eps else Q(1,2)
    diagonal=[]
    for i,u in enumerate(rect):
        # Half-difference from p. 10, now in probability units.
        f=[((h*r+d*v)/2+lam*(sign(s,bits(u))+Q(v,18)))/512
           for s,(r,v) in enumerate(zip(rr,vv))]
        unit=lcm(*(a.denominator for a in f))
        w=[int(a*unit) for a in f]
        assert sum(w)==0 and sum(map(abs,w))==unit
        assert Q(sum(v*a for v,a in zip(vv,w)),6*unit)==d/2+lam/18
        sep=set()
        for m,t in masks:
            bins=[0]*512
            for s,a in enumerate(w):bins[m&s]+=a
            tv=Q(sum(map(abs,bins)),unit)
            if tv>2*eps:sep.add(m)
            detects=bool(t>>i&1) and (eps==0 or t.bit_count()==3)
            assert (tv>2*eps)==detects
            if t>>i&1 and t.bit_count()==3:
                assert tv==(3*h/4+lam/2 if eps else lam)
        if i in (0,4,8):diagonal.append(sep)
    assert all(diagonal) and all(not x&y for x,y in combinations(diagonal,2))
print('PASS 12906 local sign histograms, nine separating sets, disjoint diagonal lower bounds at 0, 1/6, 3/10')

