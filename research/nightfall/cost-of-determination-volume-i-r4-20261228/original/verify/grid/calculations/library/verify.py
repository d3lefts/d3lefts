"""Finite backchecks of the publication synthesis. Uses no generator routines."""
from pathlib import Path
import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from fractions import Fraction
from math import prod
from bisect import bisect_left
if not __debug__:raise SystemExit("Do not run with -O")
D=Path(__file__).parent/'tables'
def read(n):
    with (D/n).open() as f:return list(csv.DictReader(f))

# Regenerate legal reports by omitted alignments instead of forbidden supports.
all9=set(range(9))
lines=[set(range(3*i,3*i+3)) for i in range(3)] + [set(range(i,9,3)) for i in range(3)]
pairs={frozenset(s) for line in lines for s in combinations(line,2)}
regions=[frozenset(c) for k in range(10) for c in combinations(all9,k)]
legal=[s for s in regions if any(s.isdisjoint(p) for p in pairs)]
rect=[frozenset(all9-a-b) for a,b in product(lines[:3],lines[3:])]
inc={s:frozenset(i for i,x in enumerate(rect) if x<=s) for s in legal}
assert Counter(map(len,inc.values()))=={0:328,1:126,3:24} and len(legal)==478
assert all(sum(i in x for x in inc.values())==22 for i in range(9))
# Construct the actual two-grid report partition and verify each Cartesian class.
blocks=[]
for orient in (lines[:3],lines[3:]):
    for add in (-1,0,1,2):
        blocks.append([frozenset(all9-s|({sorted(s)[add]} if add>=0 else set())) for s in orient])
singles=[sorted([s for s in legal if inc[s]=={r}],key=lambda v:tuple(sorted(v))) for r in range(9)]
blocks+=list(zip(*singles))
assert len(blocks)==22 and len(set().union(*blocks))==sum(map(len,blocks))==150
def partition(A):return Counter(i for s in A for i in inc[s])==Counter(range(9))
assert all(partition(a) for a in blocks)
damaged=list(blocks[0]);damaged[0]=damaged[1]
assert not partition(damaged)
bundle_cost=[]
for a,b in product(blocks,repeat=2):
    hits=Counter((i,j) for x in a for y in b for i in inc[x] for j in inc[y])
    assert hits==Counter(product(range(9),repeat=2))
    bundle_cost.append(len(a)*len(b))
# Direct enumeration of all 228,484 paired labels gives a lower bound without bundle assumptions.
cap=sorted((len(x)*len(y) for x in inc.values() for y in inc.values()),reverse=True)
assert len(cap)==228484
def prefix(S):
    t=[0]
    for x in S:t.append(t[-1]+x)
    return t
up=prefix(sorted(bundle_cost))
lo=prefix(cap)
one=prefix(sorted(map(len,blocks)))
rows=read('paired_prices.csv')
assert len(rows)==484
for q,r in enumerate(rows,1):
    best=min(one[a]*one[b] for a,b in product(range(1,23),repeat=2) if a*b>=q)
    assert int(r['q'])==q and int(r['free_menu'])==up[q]==bisect_left(lo,81*q)
    assert int(r['cartesian_menu'])==best and int(r['excess'])==best-up[q]
    a,b=map(int,(r['factor_a'],r['factor_b']))
    assert a*b>=q and one[a]*one[b]==best
assert lo[-1]==81*484 and up[65]==603 and up[-1]==22500
print("PASS 478 reports, 22 classes, 228484 paired labels, 484 optima, damaged partition rejected")
# Full masks histograms on traceless and identity Pauli strings.
hist=Counter()
for v in regions:
    hist[sum(v<=s for s in legal)]+=3**len(v)
assert sum(hist.values())==4**9
def dim(q): return sum(v*w for a,v in hist.items() for b,w in hist.items() if a*b>=q)
assert (sum(v for a,v in hist.items() if a>=22),dim(484),dim(485))==(6265,96952033,83666008)
print("PASS full Pauli counts 6265 / 96952033 / 83666008 including constants")
# For k <= 4 avoid any pruning. Obtain all Cartesian minima by downward closure.
peaks=read('peaks.csv')
for k in range(1,5):
    capk=22**k
    fixed=[150**k+1]*(capk+1)
    for t in product(range(1,23),repeat=k):
        q=prod(t)
        fixed[q]=min(fixed[q],prod(one[a] for a in t))
    for q in range(capk-1,0,-1):fixed[q]=min(fixed[q],fixed[q+1])
    u=prefix(sorted(prod(map(len,L)) for L in product(blocks,repeat=k)))
    best=max((Fraction(fixed[t],u[t]),t) for t in range(1,capk+1))
    p=peaks[k-1]
    assert best==(Fraction(p['peak_ratio']),int(p['one_peak_q']))
    if k==4:assert (u[30976],fixed[30976])==(6863616,12960000)
    print("PASS independent Cartesian enumeration for k =",k,"peak",best)
# Verify filtered tensor rule with arbitrary two-dimensional binary block maps.
# Represent each block by its full row space inside F_2^2. Include zero and repeats.
spaces=[(0,),(0,1),(0,2),(0,3),(0,1,2,3)]
models=list(combinations_with_replacement(spaces,3))
def dot(x,y):return (x&y).bit_count()%2
def levels(A,n):
    wt=[sum(any(dot(x,f) for f in B) for B in A) for x in range(1<<n)]
    return [min([wt[x] for x in range(1<<n) if dot(x,f)] or [len(A)]) for f in range(1<<n)]
def tensor(a,b):return ((a&1)*b)^(((a>>1)&1)*(b<<2))
def span(S):
    V={0}
    for s in S:V|={x^s for x in V}
    return V
def times(a,b):
    return (a if b&1 else 0)^((a<<1) if b&2 else 0)
def poly(factors):
    a=1
    for f in factors:a=times(a,f)
    return a
for a in models:
    h=levels(a,2)
    for q in range(1,4):
        W={f for f in range(4) if h[f]>=q}
        J=span(poly(v) for T in combinations(a,q) for v in product(*T))
        assert W=={f for f in range(4) if poly([f]*q) in J}
        assert all(poly(t) in J for t in product(W,repeat=q))
    for b in models:
        g=levels(b,2)
        t=[[tensor(i,j) for i in A for j in B] for A in a for B in b]
        actual=levels(t,4)
        for q in range(1,10):
            pred=span(tensor(i,j) for i,j in product(range(4),repeat=2) if h[i]*g[j]>=q)
            assert pred=={u for u in range(16) if actual[u]>=q}
print("PASS 105 binary product-ideal checks and 11025 tensor subspaces, including all mixed targets")
# The exact-versus-approximate example on missing-bit reports.
for n in range(2,10):
    xs=list(product((-1,1),repeat=n))
    for j in range(n):
        bins={}
        for x in xs:
            key=x[:j]+x[j+1:]
            bins.setdefault(key,[]).append(sum(x))
        assert max(max(z)-min(z) for z in bins.values())==2
    assert max(map(sum,xs))-min(map(sum,xs))==2*n
print("PASS missing-bit controls, 2 to 9 bits, errors 1/n and 1")

