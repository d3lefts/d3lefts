"""Exact controls for finite layer estimates. No external packages."""
from fractions import Fraction as F
from math import comb as C
from itertools import combinations
if not __debug__: raise RuntimeError("Assertions must be enabled")

def sets(n,k):
    return [sum(1<<j for j in a) for a in combinations(range(n),k)]
def price(n,u,rows):
    for c in range(n+1):
        if any(all((s&e).bit_count()>=u for e in rows) for s in sets(n,c)):
            return c
    return n+1
def one(n,q,p,a):
    v=n-q+1; k=a+q-1
    m=1+(a+p-1)//p
    bad=sum(C(p,t)*C(n-p,k-t) for t in range(q))
    return m, F(C(v,a),m)*(1-m*F(bad,C(n,k)))
def construction(n,q,p,a):
    k=a+q-1; v=n-q+1; b=n-p
    m,bound=one(n,q,p,a)
    # Cover an initial segment of size p+a by p-sets. The last can overlap.
    forces={((1<<p)-1)<<min(j*p,a) for j in range(m)}
    assert len(forces)==m and price(n,p,forces)==p+a
    s_pass={s for s in sets(n,k) if all((s&e).bit_count()>=q for e in forces)}
    # Enumerate all anchors. Count direct pair witnesses and deletion failures.
    anchors=sets(n,q-1); candidates=sets(n,a); U=(1<<n)-1
    total=0; best=0; steps=0
    for A in anchors:
        family={U^W for W in candidates if not W&A}
        assert len(family)==C(v,a)
        retained=[U^W for W in candidates if not W&A and A|W in s_pass]
        for e in retained:
            S=A|(U^e)
            assert e not in forces and [f for f in family if (f&S).bit_count()<q]==[e]
            steps+=1
        total+=len(retained)
        if best<=len(retained):best=len(retained); saved=family; bestA=A
    assert F(total,len(anchors))>=m*bound and best>=m*bound
    assert price(n,q,forces|saved)==k+1 and price(n,p,forces|saved)==p+a
    if 1<=b<=v//2 and a==b:
        # Covers the entire high-demand slice with no extra forcing rows.
        assert price(n,p,saved)==n and price(n,q,saved)==k+1
        assert all(e.bit_count()<n for e in saved)
        assert any(x|y==U for x,y in combinations(saved,2))
        assert all(sum(((bestA|(U^e))&w).bit_count()<q for w in saved)==1 for e in saved)
    return steps
count=steps=0
for n in range(2,10):
    for p in range(2,n+1):
        for q in range(1,p):
            for a in range(n-p+1):
                steps+=construction(n,q,p,a)
                count+=1
print('Anchor constructions N=2..9, all (N,q,p,a):',count,'private witnesses:',steps)
# Bound the possible higher proof sizes without using the two-candidate shortcut.
for d,want in [(12,3),(13,2)]:
    n=32;q=1;p=d+1
    b=n-p; M=min(n//2,b)
    U=[F(C(n,min(M,j*p)),j+1) for j in range(0,b+1)]
    a=min(M,(want-1)*p); m,L=one(n,q,p,a)
    assert m==want and L=={12:200359161,13:235714740}[d]
    assert [j+1 for j,u in enumerate(U) if u>=L]==[want]
    assert F(C(n,M),b+2)<L
    print('N=32 d=',d,'layer',a,'lower',L,'largest rival',max(u for j,u in enumerate(U) if j+1!=m),'forced H_p',m)
# Uniform complementary rows at a=b. Check the entire feasible slice
# independently by the envelope and the sizes of the two-row construction.
cases=0
for v in range(2,151):
    for b in range(1,v//2+1):
        for q in (1,2,7,41):
            n=v+q-1;p=n-b
            if p<=q:continue
            assert max(F(C(v,a),1+(a+p-1)//p) for a in range(b+1))==F(C(v,b),2)
            assert 0 < b <= v-b
            cases+=1
print('Exact high-demand envelope checks:',cases)
