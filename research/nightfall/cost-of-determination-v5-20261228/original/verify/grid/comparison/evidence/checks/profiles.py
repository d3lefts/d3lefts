"""Finite exhaustive consistency checks independent of the source package. No optimization solvers."""
from itertools import product,combinations
if not __debug__: raise RuntimeError('enable assertions')
def sub(u,v):return u&v==u
def mins(A):
    return {e for e in A if not any(f!=e and sub(f,e) for f in A)}
def mu(g):
    return {u:w for u,w in enumerate(g)
            if w>max([0]+[v for r,v in enumerate(g) if r!=u and sub(r,u)])}
def err(J,U,q):
    return max([0]+[w for v,w in J.items() if (v&U).bit_count()<q])
def th(g):
    m=3; I=7; ms=range(8); J=mu(g)
    for U in ms:
        for b in range(3):
            affordable=any(g[7^V]<=b and ((V&U).bit_count()+4*(V&~U).bit_count()<=3) for V in ms)
            assert affordable==(g[I^U]<=b)
        for q in range(1,5):
            brute=max(g[7^V] for V in ms if sub(V,U) and (U^V).bit_count()<q)
            assert brute==err(J,U,q)
ng=0
for g in product(range(3),repeat=8):
    if all(g[u]<=g[v] for u in range(8) for v in range(8) if sub(u,v)):
        th(g);ng+=1
print("PASS all",ng,"isotone maps on three labels with values 0, 1, 2 incl. positive baselines")
def checklist(rows,m,q,prices):
    ok=lambda E,U:(E&U).bit_count()>=q
    cost=lambda U:sum(p for i,p in enumerate(prices) if U>>i&1)
    menus=range(1<<m)
    passed={u for u in menus if all(ok(e,u) for e in rows)}
    if not passed:return None
    opt=min(map(cost,passed))
    cheap={u for u in menus if cost(u)<opt}
    fails=set(menus)-passed
    def ch(universe):
        # All enabled-input 1-certificates vs. a binary recovery experiment with one reference case.
        for n in range(len(rows)+1):
            for S in combinations(sorted(rows),n):
                decision=all(any(not ok(e,u) for e in S) for u in universe)
                seen={tuple(int((e&u).bit_count()<q) for e in S) for u in universe}
                assert decision==((0,)*n not in seen)
                if decision:return n,tuple(S)
        raise AssertionError
    a=ch(cheap);b=ch(fails)
    assert a[0]<=b[0]
    return opt,a,b,passed
nf=0
for bits in range(256):
    A={x for x in range(8) if bits>>x&1}
    if mins(A)!=A:continue
    for q,p in product(range(1,4),product(range(3),repeat=3)):
        if checklist(A,3,q,p):nf+=1
print("PASS",nf,"feasible price and certificate tasks, all three-label clutters, zero prices allowed")
a=checklist({3,6,12},4,1,[1]*4);b=checklist({3,12},4,1,[1]*4)
assert a[:2]==b[:2]==(2,(2,(3,12))) and 9 in b[3]-a[3]
assert (a[2][0],b[2][0])==(3,2)
print("PASS same price, proof and optimum menu BC. AD passes only the second task")
# Check both channels using brute force over WHOLE received vectors and
# original cases. Shared labels charge one replacement however many components differ.
labels=(0,1,2);edges=({0,1},{1,2}); weights=(1,3)
plans=[tuple(j for j,E in enumerate(edges) if i in E) for i in labels]
def rosters(h):
    worlds=list(product(range(h),repeat=2))
    ret=[list(product(range(h),repeat=len(p))) for p in plans]
    losses={x:[max([0]+[weights[j] for j in range(2) if x[j]==a[j]]) for a in worlds] for x in worlds}
    for upper in [False,True]:
        def harm(receipt,U,t):
            cases=[]
            for x in worlds:
                n=sum(any(((r==x[j]) if upper else (r!=x[j])) for r,j in zip(R,plans[i]))
                      for R,i in zip(receipt,U))
                if n<=t:cases.append(x)
            if not cases:return 0
            return min(max(losses[x][a] for x in cases) for a in range(len(worlds)))
        count=0
        for u in range(8):
            U={i for i in labels if u>>i&1}
            for t in range(4):
                vals=[(len(U)-d,max(harm(R,V,t) for R in product(*(ret[i] for i in V))))
                      for d in range(1+len(U)) for V in combinations(sorted(U),d)]
                for s in range(4):
                    observed=max(x for l,x in vals if l<=s)
                    deletion=s+(h*t if upper else (h*t)//(h-1))
                    predicted=max([0]+[w for E,w in zip(edges,weights) if len(U&E)<=deletion])
                    assert observed==predicted
                    count+=1
        yield count
print("PASS",sum(sum(rosters(h)) for h in [2,3,4,5]),"direct joint receipt risks, two overlapping jumps, h=2..5")
# Compute cost by brute-force Hamming minimax on all h symbols for a single jump.
for h in range(2,6):
    for d in range(7):
        words=list(product(range(h),repeat=d))
        assert min(max(w.count(c) for c in range(h)) for w in words)==(d+h-1)//h
        assert min(max(d-w.count(c) for c in range(h)) for w in words)==d-d//h
print("PASS single-component receipt radii, h=2..5 and d=0..6")
