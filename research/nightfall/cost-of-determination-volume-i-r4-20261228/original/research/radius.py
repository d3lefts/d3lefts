"""Local sensitivity under box perturbations. Exhaust all three-label families Q containing nonempty increasing P."""
from itertools import product
from fractions import Fraction as R
def price(w,i):
    return sum(v for j,v in enumerate(w) if i&(1<<j))
N=0;hidden=0;visible=0;cuts=0
for code in range(1,256):
    P=[i for i in range(8)if code>>i&1]
    if any(u|i not in P for u in P for i in range(8)):continue
    outside=sorted(set(range(8))-set(P))
    for extra in range(1<<len(outside)):
        false=[v for i,v in enumerate(outside) if extra>>i&1]
        for w in [(1,1,1),(1,2,3),(2,2,3),(3,7,2)]:
            true=lambda p:min(price(p,x)for x in P)
            cand=lambda p:min(price(p,x)for x in P+false)
            if cand(w)<true(w) or not false:continue
            N+=1
            d=min(max(R(price(w,x)-price(w,y),(x^y).bit_count()) for y in P) for x in false)
            assert d>=0 and ((d==0)==any(price(w,x)==true(w) for x in false))
            if d==0:visible+=1
            else:hidden+=1
            for t in [R(1,10),R(1,2),R(3,4),d,(d+min(w))/2]:
                if t>=min(w):continue
                corners=[tuple(x+t*i for x,i in zip(w,sign)) for sign in product([-1,1],repeat=3)]
                assert any(cand(z)<true(z)for z in corners)==(t>d)
                cuts+=1
print('Equal-price incomplete cases:',N,'immediately exposed:',visible,'positive radius:',hidden)
print('Closed perturbation boxes checked at all eight corners:',cuts)

