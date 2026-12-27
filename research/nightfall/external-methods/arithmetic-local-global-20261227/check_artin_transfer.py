from itertools import product
from fractions import Fraction as Q
from math import gcd
# S3 classes identity, transposition, 3-cycle. Rows cyclic subgroups.
chars=[(1,1,1),(1,-1,1),(2,0,-1)]
def fixed(c):return (c[0],Q(c[0]+c[1],2),Q(c[0]+2*c[2],3))
def char_from_r(r):a,b,c=r;return (a,2*b-a,Q(3*c-a,2))
def mix(v):return tuple(sum(v[i]*chars[i][j] for i in range(3)) for j in range(3))
for v in product(range(5),repeat=3):
 c=mix(v);r=fixed(c);assert char_from_r(r)==c
 assert tuple(Q(sum(w*a*b for w,a,b in zip((1,3,2),c,t)),6) for t in chars)==v
print('S3 multiplicity/rank inversion:',125,'pass')
for omit in range(3):
 seen={}
 for v in product(range(4),repeat=3):
  r=fixed(mix(v));key=tuple(x for i,x in enumerate(r) if i!=omit)
  if key in seen and seen[key]!=v:
   print('S3 omitted report',omit,seen[key],v,'same retained',key);break
  seen[key]=v
# C2^2: four characters, four cyclic classes; subgroup rank is identity total,
# or sum of trivial-on-generator character multiplicities.
G=list(product(range(2),repeat=2));T=[[(-1)**sum(a*b for a,b in zip(g,h)) for g in G] for h in G]
for v in product(range(4),repeat=4):
 c=[sum(v[j]*T[j][i] for j in range(4)) for i in range(4)]
 r=[c[0]]+[Q(c[0]+x,2) for x in c[1:]]
 rec=[r[0]]+[2*x-r[0] for x in r[1:]]
 assert tuple(Q(sum(rec[i]*T[j][i] for i in range(4)),4) for j in range(4))==v
print('C2^2 multiplicity/rank inversion: 256 pass')
# For cyclic groups exact character weight labels 0..n-1; tensor fixed
# dimension counts pairs labels summing to zero mod n. Compare character
# orthogonality without floating roots: direct congruence enumeration.
count=0
for n in range(2,9):
 for a,b in product(product(range(n),repeat=2),repeat=2):
  inv=sum(1 for k in a for l in b if (k+l)%n==0)
  prod=a.count(0)*b.count(0)
  excess=sum(a.count(k)*b.count((-k)%n) for k in range(1,n))
  assert inv==prod+excess
  count+=1
print('cyclic tensor fixed-part counts:',count,'pass')
