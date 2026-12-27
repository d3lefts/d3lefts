"""Independent finite group model of the length and adjacent-map formulas.
Does not construct synthetic arithmetic cohomology, verify Selmer comparison,
or verify any BSD assertion.
"""
from itertools import combinations_with_replacement, product

def cquot(p,e,m):
    return p**min(e,m)
def killed(p,e,m):
    mod=p**e
    return [x for x in range(mod) if x*p**m%mod==0]
def cardinal_power(p,x):
    k=0
    while x>1:
        assert x%p==0
        x//=p;k+=1
    return k
profiles=[()] + [x for n in range(1,4) for x in combinations_with_replacement(range(1,5),n)]
checks=0;mapchecks=0;plateaus=0
for p in [2,3,5]:
    # Direct enumerations for cyclic factors; products use exact cardinalities.
    for e,m in product(range(1,5),range(6)):
        a,b=cquot(p,e,m),cquot(p,e,m+1)
        up=[x*p%b for x in range(a)]
        ak=cardinal_power(p,sum(y==0 for y in up))
        low=killed(p,e,m);high=killed(p,e,m+1)
        im={p*x%(p**e) for x in high}
        ck=cardinal_power(p,len(low)//len(im))
        assert ak==ck==int(e<=m)
        mapchecks+=2
    for rank,C,S in product(range(4),profiles,profiles):
        b=[rank*m+sum(cardinal_power(p,cquot(p,e,m)) for e in C)+sum(cardinal_power(p,len(killed(p,e,m))) for e in S) for m in range(6)]
        a=[sum(e<=m for e in C) for m in range(6)]
        c=[sum(e<=m for e in S) for m in range(6)]
        for m in range(5):
            assert b[m+1]-b[m]==rank+sum(e>m for e in C+S)
            if b[m+1]==b[m]:
                assert rank==0 and all(e<=m for e in C+S)
                assert b[m:]==[b[m]]*(6-m)
                plateaus+=1
            checks+=1
        for j in range(1,5):
            assert a[j]-a[j-1]==C.count(j)
            assert c[j]-c[j-1]==S.count(j)
            assert 2*b[j]-b[j-1]-b[j+1]==C.count(j)+S.count(j)
            checks+=3
        assert (b[5]==b[4])==(rank==0)
# Negative control: a general nondecreasing length ledger need not stay flat.
assert [0,1,1,2][1]==[0,1,1,2][2] and [0,1,1,2][3]>[0,1,1,2][2]
print(f"cyclic-map checks: {mapchecks}; model identities: {checks}; stable plateaus: {plateaus}; generic plateau negative control PASS")
