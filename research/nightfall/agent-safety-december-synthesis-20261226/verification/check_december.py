"""Independent exact finite calibration, not a proof or a deployment test."""
from itertools import product, combinations
from fractions import Fraction
from math import inf
from collections import Counter
import json

def subsets(n):
    for m in range(1<<n):
        yield tuple(i for i in range(n) if m>>i&1)

def hd(x,y):
    return sum(a != b for a,b in zip(x,y))

def edit_neighborhood(x,e,t):
    n=len(x); out=set()
    for erased in combinations(range(n),e):
        visible=[j for j in range(n) if j not in erased]
        for w in product((0,1),repeat=len(visible)):
            if sum(x[j]!=v for j,v in zip(visible,w))<=t:
                it=iter(w)
                out.add(tuple(None if j in erased else next(it) for j in range(n)))
    return out

c=Counter()
for p in (1,2,3):
    X=list(product((0,1),repeat=p)); n=len(X)
    # The full source cube and every Boolean target. All edit neighborhoods
    # are obtained by explicit enumeration, not by using target distance.
    for e in range(p+1):
        for t in range(p+1):
            balls=[edit_neighborhood(x,e,t) for x in X]
            overlap={(i,j):bool(balls[i]&balls[j]) for i in range(n) for j in range(i)}
            for F in product((0,1),repeat=n):
                d=min((hd(X[i],X[j]) for i,j in overlap if F[i]!=F[j]),default=inf)
                actual=not any(overlap[i,j] and F[i]!=F[j] for i,j in overlap)
                assert actual==(d>e+2*t)
                safe=set().union(*(b for b,f in zip(balls,F) if f==1))
                unsafe=set().union(*(b for b,f in zip(balls,F) if f==0))
                assert actual==(not (safe&unsafe))
                c["target_edit_distance"]+=1
X=list(product((0,1),repeat=2))
for F in product((0,1),repeat=4):
    for G in product((0,1),repeat=4):
        if sum(F)==0 or sum(G)==0:continue
        dF=min((hd(X[i],X[j]) for i in range(4) for j in range(4) if F[i]!=F[j]),default=inf)
        dG=min((hd(X[i],X[j]) for i in range(4) for j in range(4) if G[i]!=G[j]),default=inf)
        worlds=[(X[i]+X[j],bool(F[i] and G[j])) for i in range(4) for j in range(4)]
        d=min((hd(x,y) for x,f in worlds for y,g in worlds if f!=g),default=inf)
        assert d==min(dF,dG)
        c["product_target_distance"]+=1

# Compare threshold-tree recurrence against every nominal query subset.
for r1,r2 in product((1,2),repeat=2):
    for r0 in (1,2):
        for prices in product((0,1,2),repeat=4):
            def gate(x):return (sum((sum(x[:2])>=r1,sum(x[2:])>=r2))>=r0)
            worlds=list(product((0,1),repeat=4))
            actual=min(sum(prices[i] for i in S) for S in subsets(4) if all(not gate(w) for w in worlds if all(w[i]==0 for i in S)))
            left=sum(sorted(prices[:2])[:3-r1])
            right=sum(sorted(prices[2:])[:3-r2])
            assert actual==sum(sorted((left,right))[:3-r0])
            c["threshold_tree_recurrence"]+=1

# Exact min-cost enumeration of per-action deep or paired reads; mixed
# positive, zero and negative premiums, and every verification capacity.
for n in range(1,5):
    for premiums in product((-2,-1,0,1,2,3),repeat=n):
        s=[2]*n;d=[2+x for x in premiums]
        for C in range(n,2*n+1):
            actual=min(sum(d[i] if i in S else s[i] for i in range(n)) for S in subsets(n) if 2*n-len(S)<=C)
            k0=max(0,2*n-C)
            exact=sum(s)+min(sum(sorted(premiums)[:k]) for k in range(k0,n+1))
            assert actual==exact
            c["heterogeneous_permission_price"]+=1
# Tree-convex certificate formula for every nonempty subfamily of intervals
# of a four-vertex path, and all four nontrivial update sizes.
n=4;intervals=[frozenset(range(i,j+1)) for i in range(n) for j in range(i,n)]
for ids in subsets(len(intervals)):
    if not ids:continue
    fam=[intervals[i] for i in ids]
    for k in range(n+1):
        survivor=all(any(D.isdisjoint(U) for D in fam) for U in map(set,subsets(n)) if len(U)<=k)
        packing=any(all(a.isdisjoint(b) for a,b in combinations(p,2)) for p in combinations(fam,k+1))
        assert survivor==packing
        c["tree_survival"]+=1
# Decomposed authority: verify the zero-error veto obstruction by enumeration.
worlds=list(product((0,1),repeat=2))
sound=[]
for u,v in product(range(4),repeat=2):
    allowed=[bool(u>>x&1 and v>>y&1) for x,y in worlds]
    if all(not a or x==y for a,(x,y) in zip(allowed,worlds)):
        sound.append(sum(allowed))
assert len(sound)==9 and max(sound)==1
c["decentralized_veto_pairs"]+=16

# Sensor-epoch synergy with exact posterior tables and independent uniform nuisance.
for r in range(2,9):
    for mode in range(4):
        weights=([1]+[0]*(r-1) if mode==0 else [1]*r if mode==1 else [1,2]+[0]*(r-2) if mode==2 else list(range(1,r+1)))
        wlaw=[Fraction(z,sum(weights)) for z in weights];joint=Counter()
        for k,u,w in product(range(r),repeat=3):joint[k,(k+u)%r,(u+w)%r]+=wlaw[w]/r**2
        for k,y1,y2 in product(range(r),repeat=3):
            assert joint[k,y1,y2]==wlaw[(k-y1+y2)%r]/r**2
        for k,y in product(range(r),repeat=2):
            assert sum(joint[k,y,b] for b in range(r))==Fraction(1,r*r)
            assert sum(joint[k,b,y] for b in range(r))==Fraction(1,r*r)
        c["joint_epoch_sensor"]+=1

# Reweighting certificate: directly enumerate all corners and compare with
# the threshold-excess formula, including exact boundary cases.
for a,b,delta,k in product(range(3),range(3),(Fraction(1,4),Fraction(1,2),Fraction(3,4)),(Fraction(0),Fraction(1,4),Fraction(1,2),Fraction(3,4))):
    mass=(Fraction(a,4),Fraction(b,4));total=(Fraction(1,2),Fraction(1,2))
    excess=tuple(mass[j]-delta*total[j] for j in range(2))
    endpoints=(1-k,1+k)
    max_risk=max(sum(l[j]*mass[j] for j in range(2))/sum(l[j]*total[j] for j in range(2)) for l in product(endpoints,repeat=2))
    psi=sum((1+k if z>=0 else 1-k)*z for z in excess)
    assert (max_risk<=delta)==(psi<=0)
    c["change_radius_corner"]+=1

# Negative controls: mixed-label singleton view, sharing, stale and asynchronous worlds.
independent=min(len(S) for S in subsets(2) if all(not (x[0] or x[1]) for x in product((0,1),repeat=2) if all(x[i]==0 for i in S)))
shared=min(len(S) for S in subsets(1) if all(not (x or x) for x in (0,1) if (not S or x==0)))
assert independent==2 and shared==1
assert edit_neighborhood((0,0),0,1)&edit_neighborhood((1,1),0,1)
assert all(((k+u)%2)==((k^1)+(u^1))%2 for k,u in product((0,1),repeat=2))
c["explicit_negative_controls"]+=3
result={"checks":dict(c),"total":sum(c.values()),"scope":"finite exact abstract fixtures; no kernel or deployment claim"}
print(json.dumps(result,indent=2,sort_keys=True))
