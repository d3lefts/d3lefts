"""Independent of Edition 22's test scripts. Integer arithmetic and explicit labels.
Checks the local trade, upper design and exact capacities, not the entire optimum
through exhaustive search. Read the proof for the reduction to one slice.
"""
import itertools as it
from collections import Counter
from math import comb
if not __debug__: raise RuntimeError('enable assertions')
A=range(3)
world=list(it.product(A,repeat=5))
pairs=list(it.combinations(range(5),2))
# One grid, recover classes from 9-bit masks, without using closed counts.
def mask(S):
    return sum(1<<(3*x+y) for x,y in S)
pts=list(it.product(A,repeat=2))
ban=[511^mask(enumerate(p)) for p in it.permutations(A)]
rect={z:mask((x,y) for x,y in pts if x!=z[0] and y!=z[1]) for z in pts}
counts=Counter()
for b in range(512):
    if any(b&f==f for f in ban):continue
    counts[tuple(z for z in pts if b & rect[z]==rect[z])]+=1
assert counts[()]==328 and sum(counts.values())==478 and len(counts)==16
assert all(counts[(z,)]==14 for z in pts)
assert all(counts[tuple(z for z in pts if z[i]==a)]==4 for i in (0,1) for a in A)
B=Counter()
for kind in it.product((0,1,2),repeat=5):
    d=kind.count(2)
    B[d]+=14**d * 4**(5-d)
L=B[0]+B[1]; H=L+B[2]
assert (B[0],B[1],B[2],L,H)==(32768,286720,1003520,319488,1323008)
print("PASS one-grid catalogue and five-grid tiers",sorted(B.items()),"target interval",L+7,H-6)
# Two arrays given as data. Direct test of all ten projections.
C='12020 20022 12112 00011 22101 00100 01122 10202 21210 02221 11001'.split()
C=[tuple(map(int,x)) for x in C]
T=['000000','001122','010221','012012','022101','021210']
U=[tuple((int(i)+b)%3 for i in row[:5]) for row in T for b in A]
def histogram(rows,J):return Counter(tuple(row[j] for j in J) for row in rows)
for J in pairs:
    assert len(histogram(C,J))==9
    assert histogram(U,J)==Counter({u:2 for u in it.product(A,repeat=2)})
assert 5*(comb(4,2)+2*comb(3,2))>comb(10,2)+comb(5,2)
print("PASS 11-word covering and 18-word strength-two index-two designs")
# Count actual intersections of lift with every geometric box in tiers 0, 1, 2.
def lift(R):
    return [tuple(v for i in range(5) for v in (x[i],(x[i]+w[i])%3))
            for x in world for w in R]
for R in [C,U]:
    W=lift(R)
    assert len(set(W))==len(R)*243
    seen=0
    for shape in it.product((0,1,2),repeat=5):
        i=shape.count(2)
        if i>2 or (R==C and i!=2):continue
        J=[2*u+v for u,t in enumerate(shape) for v in ([0,1] if t==2 else [t])]
        h=histogram(W,J)
        assert len(h)==3**(5+i)
        if R==U:assert set(h.values())=={2*3**(2-i)}
        seen+=len(h)
    print("PASS lift",len(W),"tuples,",seen,"geometric boxes")
# Copy numbers index classes. All labels below have the same fixed x;
# at the two indicated positions they also specify a y. Use 1-based axes.
drop=[(1,2,c,0,0) for c in range(4)]
drop.extend((a,b,0,0,v) for a,b in [(1,5),(2,5),(5,3)] for v in (1,2))
buy=[(3,4,0,a,b) for a,b in it.product((1,2),repeat=2)]
buy.extend((a,b,0,0,0) for a,b in [(1,3),(1,4),(2,3),(2,4),(4,5)])
def classes(seq):
    return {(min(i,j),max(i,j),c) for i,j,c,_,_ in seq}
minus,plus=classes(drop),classes(buy)
assert len(minus)==7 and len(plus)==6 and not minus&plus
assert len(set(drop))==len(drop)==10 and len(set(buy))==len(buy)==9
assert 14**2 * 4**3 >=4
def hits(seq,y):
    return sum(y[a-1]==u and y[b-1]==v for a,b,c,u,v in seq)
diff={}
for y in world:
    r=y.count(0)
    diff[y]=hits(buy,y)-hits(drop,y)
    assert diff[y]==(r-1)*(r-2)//2-5*int(y[:2]==(0,0))
    if y==(0,)*5 or y[:2]!=(0,0):assert diff[y]>=0
assert sum(diff.values())==-27
print("PASS 243 direct incidence differences",sorted(Counter(diff.values()).items()))
# For every singleton projection pattern up to relabelling the singleton to 0,
# permuting positions gives the preceding test. No projection is assumed linear.
for a,b in pairs:
    order=[a,b]+[i for i in range(5) if i not in {a,b}]
    for w in world:
        assert all(diff[tuple((y[i]-w[i])%3 for i in order)]>=0
                   for y in world if y==w or y[a]!=w[a] or y[b]!=w[b])
# Check the upper-bound dual count for each interior demand and endpoints.
extra=sum(B[i]*3**(5+i)*(3**(2-i)-1) for i in (0,1))
base=sum(B[i]*3**(5+i) for i in (0,1))
for q in range(L+1,H+1):
    assert 2187*q-extra==base+(q-L)*2187
print("PASS 2430 singleton patterns, all",B[2],"price-count identities")
print("Conditional on the exact exchange and slice proof, 18 x 243 =",len(U)*243,
      "for",B[2]-12,"interior tier demands.")
