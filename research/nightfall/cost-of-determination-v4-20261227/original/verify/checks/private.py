"""Exhaust rows via private purchases. A family of K-sets admits private failures
iff each one has an a-subset contained in no other member. Test arbitrary core restrictions.
No exterior algebra, no prices and no sunflower assumptions are used."""
from itertools import combinations
from math import comb
def layer(n,k):
    return [sum(1<<i for i in ids) for ids in combinations(range(n),k)]
def audit(n,k,q,t):
    a=k-q+1
    v=n-q+1
    C=(1<<t)-1
    purchases=[x for x in layer(n,k) if (C&x).bit_count()>=q]
    cap=comb(v,a)-comb(n-t,a)
    patterns=[sum(1<<j for j,x in enumerate(purchases) if x&u==u) for u in layer(n,a)]
    hit=[tuple(p for p in patterns if p>>j&1) for j in range(len(purchases))]
    count=0; best=0
    def dfs(i,s):
        nonlocal count,best
        count+=1
        best=max(best,s.bit_count())
        for j in range(i,len(purchases)):
            g=s|(1<<j)
            if all(any((p&g)==1<<b for p in hit[b]) for b in range(j+1) if (g>>b)&1):
                dfs(j+1,g)
    dfs(0,0)
    assert best<=cap,(n,k,q,t,best,cap)
    # Check simultaneous attainment here as a separate test.
    assert best==cap,(n,k,q,t,best,cap)
    return count
total=cells=0
for n in range(1,8):
    for k in range(1,n+1):
        for q in range(1,k+1):
            for t in range(q,n+1):
                if sum((x&((1<<t)-1)).bit_count()>=q for x in layer(n,k))>17:continue
                total+=audit(n,k,q,t)
                cells+=1
print("core-restricted parameters",cells,"admissible subfamilies (including empty)",total)
print("attained the rank cap in every tested parameter set")
