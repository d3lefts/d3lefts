"""Checks for Study 00, Theorem 11 and Corollary 12 and Guide p. 14.
All computations use integers or fractions. No numerical rank thresholds."""
from itertools import combinations,product
from math import gcd
if not __debug__:raise RuntimeError("enable assertions")
# Hamming overlap by explicit received words for a clean binary channel.
# The erased symbol is visible. Enumerate every received word and all
# input pairs up to relabelling, without using a distance decoder.
for n in range(8):
    for h in range(n+1):
        x=(0,)*n
        y=(1,)*h+(0,)*(n-h)
        costs=set()
        for w in product((0,1,None),repeat=n):
            bad=lambda a:sum(v is not None and v!=u for v,u in zip(w,a))
            costs.add((w.count(None),max(bad(x),bad(y))))
        for s,t in product(range(n+2),repeat=2):
            common=any(a<=s and b<=t for a,b in costs)
            assert common==(h<=s+2*t)
print("PASS received-word intersections for 0 to 7 blocks including excess failure budgets")
# Price the surviving designs by enumerating 5^6 possible counts of distinct
# row and column reports. A remaining deficit can only use the corresponding
# singleton reports. The two regime checks rely on the already audited sets E_u.
profiles=list(product(range(5),repeat=6))
for exact in (True,False):
    out=[]
    for q in range(1,25):
        best=None
        for p in profiles:
            deficits=[max(0,q-p[i]-p[j]) for i in range(3) for j in range(3,6)]
            if max(deficits)>(14 if exact else 0):continue
            price=sum(p)+sum(deficits)
            best=price if best is None else min(best,price)
        assert best==(3*q if q<=8 else 9*q-48 if exact and q<=22 else None)
        out.append(best)
    print("PASS q=1..24", "exact" if exact else "positive noise below saturation", out)
# Raw linear observation matrix for the first jet coefficients at the
# chart center. Use cross product with the line instead of projection.
def block(t,line):
    n=(0,-t,1,0)
    m=(t,-t*t,0,1)
    raw=[[v*x-u*y for x,y in zip(m,n)] for v,u in zip(n[1:],m[1:])]
    if line==(0,0,0):return raw
    return [[line[i]*v-line[j]*u for u,v in zip(raw[i],raw[j])]
            for i,j in combinations(range(3),2)]
def rank(mat):
    pivots={}
    for w in mat:
        for j in range(len(w)):
            z=w[j]
            if not z:continue
            if j not in pivots:
                pivots[j]=w
                break
            u=pivots[j]
            w=[u[j]*x-z*y for x,y in zip(w,u)]
    return len(pivots)
def det(rows):
    if len(rows)==1: return rows[0][0]
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]) if x)
def full(mat):
    return any(det(m) for m in combinations(mat,4))
nodes=list(range(-3,4))
lines=[u for u in product(range(-2,3),repeat=3)
       if gcd(*u)==1 and next(x for x in u if x)>0]+[(0,0,0)]
triples=0
for L in lines:
    mat={t:block(t,L) for t in nodes}
    for a,b,c in combinations(nodes,3):
        assert rank(mat[a]+mat[b]+mat[c])==4
        assert full(mat[a]+mat[b]+mat[c])
        triples+=1
for a,b in combinations(nodes,2):
    L=(-a,1,0)
    assert rank(block(a,L)+block(b,L))<4
    assert not full(block(a,L)+block(b,L))
print("PASS",triples,"first-jet triple ranks over",len(lines),"line choices and all 21 pair-loss controls")
print("Finite checks only. The universal-line proof is algebraic.")

