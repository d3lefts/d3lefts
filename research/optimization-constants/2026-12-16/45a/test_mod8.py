from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,prod
from collections import Counter

def order(q):
    assert q>2 and all(q%d for d in range(2, int(q**.5)+1))
    a=2%q
    for d in range(1,q):
        if a==1:return d
        a=2*a%q
    raise ValueError(q)

def law(qs, H):
    """Return exact probabilities of (survivor weights) for a CRT-independent unit.
    Enumerate actual residue assignments, without quotient by translations."""
    ds=list(map(order,qs));D=lcm(*ds);g=gcd(D,H)
    out=Counter()
    for phases in product(*(range(-1,d) for d in ds)):
        count=prod(q-d if a==-1 else 1 for q,d,a in zip(qs,ds,phases))
        kept=[0]*g
        for r in range(D):
            if all(a==-1 or r%d!=a for d,a in zip(ds,phases)):
                kept[r%g]+=1
        out[tuple(F(g*kept[s%g],D) for s in range(H))]+=F(count,prod(qs))
    assert sum(out.values())==1
    return out

def hit_profile(base, H):
    ds=[order(q) for q,a in base]; T=lcm(*ds,H)
    return [sum(all(a is None or i%d!=a for d,(q,a) in zip(ds,base))
                for i in range(s,T,H)) for s in range(H)]

def expectation(P,V,kappa):
    return sum(w*min(F(1,2),kappa*sum(p*x for p,x in zip(P,v))) for v,w in V.items())

# Full 24-prime base from Salavatov. An active q=3 residue kills evens;
# an active q=17 residue kills 1 mod 8. All other base prime residues miss powers of 2.
base_qs=[3,7,5,13,37,109,19,73,31,11,41,61,151,17,257,97,241,29,113,43,127,8191,53,157]
base=[(q,0 if q==3 else 1 if q==17 else None) for q in base_qs]
p8=hit_profile(base,8)
p4=hit_profile(base,4)
assert p8==[0,0,0,8190,0,8190,0,8190]
assert [p8[i]+p8[i+4] for i in range(4)]==p4
# 673 is one of the 400 treated units (order 48).
v4,v8=law([673],4),law([673],8)
k=F(1,2*sum(p8))*F(60,59)
u4,u8=expectation(p4,v4,k),expectation(p8,v8,k)
assert u8 < u4
print('p8=',p8,'p4=',p4,'multiplier=',k)
print('mod4=',u4,'mod8=',u8,'gain=',u4-u8)
for qs in ([17],[97],[241],[17,41],[5,17],[13,17]):
  v4,v8=law(qs,4),law(qs,8)
  proj=Counter()
  for v,w in v8.items():
    proj[tuple((v[i]+v[i+4])/2 for i in range(4))]+=w
  assert proj==v4,qs
  for base in ([(3,0),(257,1),(97,None)], [(3,None),(257,0),(97,6)],[(3,1),(257,None),(97,None)]):
    P=hit_profile(base,8);Q=[P[i]+P[i+4] for i in range(4)]
    for j in range(1,17):
      k=F(j,16*sum(P))
      assert expectation(P,v8,k)<=expectation(Q,v4,k),(qs,base,j)
print('PASS: 288 exact comparisons; all mod-8 laws coarsen to mod-4 laws.')
