"""Independent finite audits of the bound, including the endpoint refinements."""
from itertools import combinations, product
from math import comb,prod
from functools import lru_cache

# Integer charge for a balanced list of square-free layers
def layers(alpha):
    m=max(alpha);L=[set()for j in range(m)]
    pos=0
    for j,k in enumerate(alpha):
        for a in range(k):
            assert j not in L[pos]
            L[pos].add(j)
            pos=(pos+1)%m
    return L

def original(p,L):
    charge={2:p,3:p+3,4:2*p+3}
    z=L.count(2)
    return sum(charge.get(s,((s+1)//2)*p+(s//2)**2) for s in L) - (z//2)*(p-2)

def refined(p,L):
    assert p in (3,4)
    pairs=L.count(2);triples=L.count(3);fours=L.count(4)
    used=0
    if pairs%2:
        if triples:
            pairs-=1;triples-=1
        else:
            assert pairs>=3
            pairs-=3
        used+=1
    return (p+2)*(pairs//2)+(p+3)*triples+(7 if p==3 else 10)*(used+fours)

def rule(p,r):
    assert r>=3
    if p==3:return 3*r-2*(r%2)
    if p==4:return 7*r//2
    return (3*p+4)*r//4

def charges(p,r):
    for m in range(1,r+1):
        a,b=divmod(m+r,m)
        if a+(b>0)>p:continue
        L=[a]*(m-b)+[a+1]*b
        assert original(p,L)<=(3*p+4)*r//4
        if p in (3,4):
            value=refined(p,L)
            assert value<=original(p,L) and value<=rule(p,r)
            yield value
        else:yield original(p,L)

if __name__=='__main__':
    total=0
    for p in (3,4):
        for alpha in product(range(13),repeat=p):
            m=max(alpha);r=sum(alpha)-m
            if r<3 or alpha.count(m)<2:continue
            assert m<=r and sum(alpha)<=2*r
            L=layers(alpha)
            assert all(sum(i in S for S in L)==x for i,x in enumerate(alpha))
            sizes=list(map(len,L))
            assert max(sizes)-min(sizes)<=1 and min(sizes)>=2
            assert sum(s-1 for s in sizes)==r
            assert refined(p,sizes)<=rule(p,r)
            total+=1
        print('p',p,'order 3 through 12, maximum assigned charges',
              [max(charges(p,r)) for r in range(3,13)])
    print('verified minimal generators',total)
    total=0
    for p in range(3,44):
        for r in range(3,121):
            for v in charges(p,r):total+=1
    print('admissible triples p,r,m',total)
    # The three-layer discount only improves, and is not an asserted optimum.
    assert max(charges(3,3))==7 and max(charges(4,3))==10
    # The simple alternative bound U <= 3pr/4 is false for the old schedule.
    assert original(5,[5])==19 and 19>3*5*4/4
