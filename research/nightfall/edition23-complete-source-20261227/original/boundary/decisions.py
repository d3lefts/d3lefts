"""Direct word tests, exhaustive deletion checks and an intermediate allowance control."""
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache
if not __debug__:raise RuntimeError('Enable assertions')
@lru_cache(None)
def radius(h,widths):
    V=range(h)
    # Literal receipts. The count for a value is its Hamming distance
    # to the nearest admissible word, independent of other coordinates.
    return min(max(sum(v in A for A in z) for v in V)
               for z in product(*(list(combinations(V,w)) for w in widths)))
def fail(words,h,t):
    return any(all(any(sum(x!=y for x,y in zip(z,w))<=t for w in family)
                   for family in words) for z in product(range(h),repeat=len(words[0][0])))
for t in range(4):
    rep=[fail([[(i,)*m] for i in range(3)],3,t) for m in range(5)]
    assert rep==[2*m<=3*t for m in range(5)]
for m in range(4):
    words=[[(a,)*m] for a in range(3)]
    assert fail(words,3,1)==(m<2)
    assert fail([[tuple(int(i==a) for i in range(m))] for a in range(3)],2,1)
print('One replacement: complete trit minimum 2, no subset of the three equality tests suffices')
n=0
for h in range(2,6):
    for m in range(0,6 if h<=4 else 5):
        for w in combinations_with_replacement(range(1,h),m):
            assert radius(h,w)==(sum(w)+h-1)//h
            n+=1
print('Direct balanced-radius tests:',n)
def subsets(e):
    for k in range(len(e)+1):yield from combinations(e,k)
def menus(h,n,t,p):
    if n<=p:yield [1]*n;return
    for cheap in combinations(range(n),p):
        w=[h-1]*n
        r=min(h*t,p*(h-1))-p
        for i in cheap:
            a=min(h-2,r);w[i]=1+a;r-=a
        assert not r
        yield w
c=0
for h in range(2,5):
 for t in range(4):
  for p in range((h*t)//(h-1),h*t+1):
   for n in range(6):
    M=list(menus(h,n,t,p))
    for A in subsets(range(n)):
        for s in range(0,n+2):
            bad=any(radius(h,tuple(sorted(w[i] for i in A if i not in H)))<=t
                    for H in subsets(A) if len(H)<=s for w in M)
            assert bad==(len(A)<=p+s)
            c+=1
print('All purchases, erasures, intermediate allowances on small jumps:',c)
# A conflict on one vector component suffices. Verify full-word distance
# with two components and no projection shortcut.
for m in range(1,4):
 data=list(product(range(3),repeat=2))
 words={x:list(product(*[[(i,j) for i,j in data if i==x[0] and j!=x[1]]]*m))
        for x in data}
 for t in range(3):
    masks=[False,False]
    for z in product(data,repeat=m):
        poss=[x for x in data if any(sum(a!=b for a,b in zip(z,w))<=t for w in words[x])]
        for j in range(2):masks[j]|=len({x[j] for x in poss})==3
    assert masks==[2*m<=3*t,m<=3*t]
print("Two-component labels, joint substitutions: PASS")
