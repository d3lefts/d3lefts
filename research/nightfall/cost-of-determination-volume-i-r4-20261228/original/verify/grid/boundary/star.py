"""Direct incidence optimization with private-row reduction. No external libraries."""
from itertools import combinations
from math import comb
from functools import lru_cache
import sys
if not __debug__:raise RuntimeError("Enable assertions")
def bits(n,k):
    for G in combinations(range(n),k):
        yield sum(1<<i for i in G)
def optimize(n,E,q):
    good=lambda u:all((u&e).bit_count()>=q for e in E)
    price=next(k for k in range(n+1) if any(map(good,bits(n,k))))
    def failures(u):return frozenset(i for i,e in enumerate(E) if (u&e).bit_count()<q)
    def solve(A):
        sets=set(A)
        fixed=set().union(*(u for u in sets if len(u)==1))
        R=frozenset(u for u in sets if u.isdisjoint(fixed))
        masks=[0]*len(E)
        for k,T in enumerate(R):
            for i in T:masks[i]|=1<<k
        masks=list(set(masks)-{0})
        def possible(goal,V,left):
            if not goal:return True
            if not V or not left:return False
            w=max(V,key=lambda m:(m&goal).bit_count())
            if (w&goal).bit_count()*left<goal.bit_count():return False
            V=V-{w}
            return possible(goal&~w,V,left-1) or possible(goal,V,left)
        return len(fixed)+next(t for t in range(len(E)+1) if possible((1<<len(R))-1,set(masks),t))
    return price,solve(map(failures,bits(n,price-1))),solve(filter(bool,map(failures,range(1<<n))))
for n in range(4,13):
    m=n//2
    rows=[1|(1<<i) for i in range(1,m+1)]
    rows+=[((1<<n)-1)^t for t in bits(n,m-1) if t&1]
    # Reconstruct incidence by tracing away each data qubit on diagonal signs.
    if n<=9:
        for e in rows:
            parity=[1-2*((x&~e).bit_count()%2) for x in range(1<<n)]
            assert sum(parity)==0
            z=sum(1<<i for i in range(n) if any(parity[x]+parity[x^(1<<i)] for x in range(1<<n)))
            assert z==e
    s1=optimize(n,rows,1)
    s2=optimize(n,rows,2)
    print(n,"(price, short, complete)",s1,s2,flush=True)
    assert s1==(m,m+comb(n-1,m-2),len(rows))
    assert s2==(m+1,max(2,m-1),m)
# Second check: try all witness subsets at q=1 and 2 on small even and
# odd cases. For fixed columns enumerate every nonempty smaller menu.
for n in range(4,8):
    full=(1<<n)-1;m=n//2
    R=[(1<<i)+1 for i in range(1,m+1)]
    for x in range(1<<n):
        if x&1 and x.bit_count()==m-1:R.append(full-x)
    for q in (1,2):
        prices=[n+1]*(1<<len(R))
        for u in range(1<<n):
            passed=sum(1<<k for k,e in enumerate(R) if (u&e).bit_count()>=q)
            prices[passed]=min(prices[passed],u.bit_count())
        for i in range(len(R)):
            b=1<<i
            for x in range(len(prices)):
                if x&b:prices[x-b]=min(prices[x-b],prices[x])
        p=prices[-1]
        h=min(x.bit_count() for x,v in enumerate(prices) if v==p)
        assert (p,h)==optimize(n,R,q)[:2]
print("Direct block sums and all-subset price comparison passed")
# General demand. No reduction to the one-hit version inside this test.
ntr=0
for q in range(1,6):
  for n in range(4,9):
    for m in range(3,n//2+2):
      C=(1<<q)-1
      E=[C|(1<<(q+j)) for j in range(m)]
      V=((1<<n)-1)<<q
      E.extend((C^1)|(V^(s<<q)) for s in bits(n,m-2))
      assert all(a==b or a&b!=a for a in E for b in E)
      r1=optimize(n+q,E,q)
      r2=optimize(n+q,E,q+1)
      assert r1==(q+m-1,m+comb(n,m-2),len(E))
      assert r2==(q+m,m-1,m)
      ntr+=1
print("All four witness counts and both prices at starting demands 1 through 5:",ntr,"catalogues")
# Check diagonal reduced weights independently in a multi-hit case.
# All supports in this family are nonempty, hence trace zero.
n,m,q=6,4,3
E=[set(range(q))|{q+i} for i in range(m)]
L=set(range(q,q+n)); H=set(range(1,q))
E.extend(H|(L-set(t)) for t in combinations(L,m-2))
P=list(range(1<<(q+n)))
def parity(e,x):
    return (-1)**sum((x>>j)&1 for j in range(n+q) if j not in e)
O=[sum(parity(e,x) for e in E) for x in P]
for e in E:
    s=[parity(e,x) for x in P]
    assert sum(s)==0 and sum(a*b for a,b in zip(s,O))==len(P)
    assert e=={j for j in range(n+q) if any(s[x]+s[x^(1<<j)] for x in P)}
print("Multi-hit diagonal observable: 9 qubits, 19 terms, partial traces and exact half-gaps")
