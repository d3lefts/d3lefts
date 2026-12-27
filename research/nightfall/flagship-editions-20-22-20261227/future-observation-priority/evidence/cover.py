"""Exact controls. Python >=3.10. Run without -O. No optimization library."""
from collections import Counter
import csv, json
from fractions import Fraction as F
from itertools import combinations as comb, permutations, product
from pathlib import Path
HERE = Path(__file__).parent
if not __debug__: raise SystemExit("Assertions required")
z = json.loads((HERE/'source/NIGHTFALL_20/check/thresholds.json').read_text())
def read(file):
    with (HERE/file).open() as f: return list(csv.reader(f))[1:]
def mask(s): return sum(1<<(int(a)-1) for a in s)
def toset(row): return frozenset(map(mask,row[-1].split()))
def subset(x,y): return x & y == x
def hits(U,S): return min(len(U & s) for s in S)
rows = read('separating_sets.csv')
A, C = list(map(toset,rows[:9])), list(map(toset,rows[9:]))
P = list(permutations(range(3)))
excluded = [511 ^ sum(1 << (3*i+p[i]) for i in range(3)) for p in P]
U = {u for u in range(512) if all(not subset(x,u) for x in excluded)}
rects = [sum(1 << (3*i+j) for i,j in product(r,c))
         for r,c in product(list(comb(range(3),2)),repeat=2)]
assert len(U)==478 and len(A)==9 and len(C)==36
assert {frozenset(u for u in U if subset(r,u)) for r in rects}==set(A)
supp = {m|int(bool(a))|16*int(bool(b)) for m,a,b,v in z['lower']['terms'] if v}
cuts = set()
for r,c,t in product(P,P,[0,1]):
    trans = [1 << (3*c[j]+r[i] if t else 3*r[i]+c[j]) for i,j in product(range(3),repeat=2)]
    orbit = {sum(trans[i] for i in range(9) if m>>i&1) for m in supp}
    cuts.add(frozenset(u for u in U if any(subset(x,u) for x in orbit)))
assert cuts==set(C) and len(cuts)==36
assert set(map(len,A))=={22} and set(map(len,C))=={23}
B = set.union(set(),*C)
D = [s | (U-B) for s in C]
assert len(B)==135 and all(d&B==c for c,d in zip(C,D))
deg = {u:(sum(u in s for s in A),sum(u in s for s in C)) for u in U}
assert Counter(deg.values())=={(0,0):292,(0,3):36,(1,0):45,(1,3):36,
   (1,4):9,(1,10):36,(3,0):6,(3,12):18}
def group(m,n): return {u for u in U if deg[u]==(m,n)}
high, bare, ten, dark = group(3,12),group(3,0),group(1,10),group(0,3)
assert all((len(c&high),len(c&bare),len(c&ten),len(c&dark))==(6,0,10,3) for c in C)
assert all((len(a&high),len(a&bare),len(a&ten),len(a&group(1,0)))==(6,2,4,5) for a in A)
assert (sum(len(a&high) for a in A),sum(len(c&high) for c in C))==(54,216)
# Necessary midrange capacity obstruction. A second test enumerates all quartets.
cap = [(q,a,b,j) for q in range(7,10) for a in range(19) for b in range(7)
        for j in range(5*q-10-a-b) if 3*(a+b)+j>=9*q and 12*a+10*j>=36*q]
assert cap==[(7,18,2,4)]
inc = [sum(1<<i for i,s in enumerate(C) if u in s) for u in ten]
best=max((a|b|c|d).bit_count() for a,b,c,d in comb(inc,4))
assert best==33
# For q=21 and 22, triples on the otherwise unused reports force 18 and 27.
triples={s&dark for s in C}
blocks={frozenset().union(*(s for s in triples if r in s)) for r in dark}
assert len(blocks)==9 and set(map(len,blocks))=={4}
assert sum(map(len,blocks))==len(dark) and set.union(set(),*blocks)==dark
assert {frozenset(t) for b in blocks for t in comb(b,3)}==triples
print('Verified 9 + 36 cuts from state supports, capacity, fourfold max',best,
      'and',len(blocks),'disjoint four-label blocks.')
# Explicit 62-wire realization. Indices 0:5 selectors, 6 a, 7 b,
# 8:16 x, 17:52 y, 53:61 tag bits, in zero-based inclusive ranges.
regions={}
for tag,u in enumerate(sorted(U)):
    R=set(range(7))|({7} if u in B else set())
    R.update(8+i for i,s in enumerate(A+D) if u in s)
    R.update(53+i for i in range(9) if tag>>i&1)
    regions[u]=frozenset(R)
assert len(set(regions.values()))==478 and all(R<set(range(62)) for R in regions.values())
for i,s in enumerate(A+D): assert {u for u,R in regions.items() if 8+i in R}==s
for i,s in enumerate(C): assert {u for u,R in regions.items() if {7,17+i}<=R}==s
# Static and dynamic integer upper bounds. Static choices satisfy even enlarged D.
menus = {int(row[0]):toset(row) for row in read("purchases.csv")}
for q,row in enumerate(read('purchases.csv'),1):
    assert list(map(int,row[:5]))==[q,q-1,max(3*q,9*q-48),len(menus[q]),len(menus[q])-max(3*q,9*q-48)]
assert menus=={int(k):frozenset(v) for k,v in z["menus"].items()}
print('q  static  call  extra  LP-call  LP-extra')
for q in range(1,23):
    p0=max(3*q,9*q-48)
    p1=3*q if q<=6 else 5*q-10 if q<=9 else 9*q-48 if q<=20 else {21:159,22:177}[q]
    N=menus[q]
    assert N<=U and len(N)==p1 and hits(N,A+C+D)>=q
    if q<=6: M=N
    elif q==7:
        M=high|next(set(b) for b in comb(sorted(bare),3) if hits(high|set(b),A)>=q)
    else:
        M=high|bare
        for s in A:
            seq=sorted(s-M,key=lambda r:(deg[r][1],r))
            assert len(seq)==14 and sum(r not in B for r in seq)==5
            M.update(seq[:q-8])
    assert M<=U and len(M)==p0 and hits(M,A+D)>=q
    # Fractional values in the 45-cut relaxation. Explicit feasible solutions.
    if 7<=q<=9:
        lp=3*q+F(12,5)*(q-6)
        w={r:F(1) if r in high else F(3*(q-6),10) if r in bare
           else F(q-6,10) if r in ten else F(0) for r in U}
    elif q>=21:
        lp=p0+12*(q-20)
        w={r:F(q-20,3) if r in dark else F(q-17,5) if deg[r]==(1,0)
           else F(int(deg[r][0]>0)) for r in U}
    else: lp=p0; w={r:F(int(r in N)) for r in U}
    assert all(0<=x<=1 for x in w.values()) and sum(w.values())==lp
    assert min(sum(w[u] for u in s) for s in A+C)>=q
    # Independent dual linear bound: each row gets a nonnegative weight;
    # subtract excess loads on unit-capacity columns.
    ya,yc = ((F(1,3),F(1,15)) if 7<=q<=9 else (F(1),F(1,3)) if q>=21
             else (F(1,3),F(0)) if q<=6 else (F(1),F(0)))
    def dual(a,c):
        return q*(9*a+36*c)-sum(max(0,m*a+n*c-1) for m,n in deg.values())
    assert dual(ya,yc)==lp and dual(F(1,1 if q>=8 else 3),0)==p0
    print(q,p0,p1,p1-p0,lp,lp-p0)
print('PASS exact matching primal/dual pairs, integer menus and 62-wire control.')

