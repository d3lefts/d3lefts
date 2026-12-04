from itertools import product
from collections import Counter
from fractions import Fraction
from math import prod
maps=0; bip=0; pairchecks=0; entries=0
for q in (2,3,4,6):
    for m in (2,3,4):
        X=list(product(range(q),repeat=m))
        for coeff in product(range(q),repeat=m):
            H=[sorted({a*x%q for x in range(q)}) for a in coeff]
            tuples=list(product(*H)); Y={sum(t)%q for t in tuples}
            n=prod(map(len,H))//len(Y)
            fibers={y:set() for y in Y}; multiplicity=Counter()
            for x in X:
                t=tuple(a*z%q for a,z in zip(coeff,x)); y=sum(t)%q
                fibers[y].add(t); multiplicity[t]+=1
            assert all(len(f)==n for f in fibers.values())
            assert len(set(multiplicity.values()))==1
            maps+=1
            if m!=2: continue
            bip+=1
            J=set(H[0])&set(H[1]); assert len(J)==n
            rep=lambda s:min((s-j)%q for j in J)
            transcript={}
            for s,t in tuples:
                a,b=rep(s),rep(t); ss=(s-a)%q; tt=(t-b)%q
                assert ss in J and tt in J
                T={(a,b,(k+ss)%q,(k-tt)%q) for k in J}
                assert len(T)==n
                assert all((a+b+u-v)%q==(s+t)%q for a,b,u,v in T)
                transcript[s,t]=T; pairchecks+=1
            for x,xp in product(tuples,repeat=2):
                for y in range(q):
                    count=sum((a+b+u-v)%q==y for a,b,u,v in transcript[x]&transcript[xp])
                    actual=Fraction(count,n)
                    expected=int(sum(x)%q==y and sum(xp)%q==y)
                    assert actual==expected,(q,coeff,x,xp,y,actual,expected)
                    entries+=1
assert (maps,bip,pairchecks,entries)==(2029,65,620,60759)
print(f'maps={maps}; bipartite maps={bip}; meter basis pairs={pairchecks}; global density-entry checks={entries}')
