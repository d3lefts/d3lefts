"""Independent exhaustive checks. Run with python3 verify.py."""
from itertools import product, combinations
from math import gcd
import json
out={}
# Q cyclic of order q, D=<b>, check all ambient characters into C_q.
cases=0
for q in range(2,17):
 for b in range(1,q):
  m=q//gcd(q,b)
  for n in range(4):
   for U in product(range(m), repeat=n):
    distance=min(sum(bool(x*b*u%q) for u in U) for x in range(q) if x*b%q)
    deletion=min(h for h in range(n+1) if any(gcd(m,*v)>1 for v in combinations(U,n-h)))
    assert distance==deletion
    cases+=1
out['cyclic_ambient_families']=cases
# Exhaustive systematic binary matrices at and beyond Singleton.
out['binary_min_lengths']={}
for r in (2,3):
 for d in (3,4,5):
  for n in range(r+d-1,r*d+1):
   def valid(P):
    return all(x.bit_count()+sum((x&y).bit_count()%2 for y in P)>=d for x in range(1,2**r))
   if any(valid(P) for P in __import__('itertools').combinations_with_replacement(range(2**r),n-r)):
    out['binary_min_lengths'][f'{r},{d}']=n
    break
# All primes at once by gcd of determinants. Six rows, d=4, r=2.
rows=[(1,0),(0,1),(1,1)]*2
assert all(gcd(*(a*d-b*c for (a,b),(c,d) in combinations(S,2)))==1 for S in combinations(rows,3))
assert out['binary_min_lengths']['2,4']==6
out['Z2_rank_two_d4_triples']=20
# Compare tensor and double cone on formal generators, including internal differentials.
# x,y indicate shifted A,C. i,j are degrees before shifting.
def sign(i): return (-1 if i%2 else 1)
def phi(i,x,y): return sign(i*y+x*y)
checks=0
for i,j,x,y in product(range(-3,4),range(-3,4),range(2),range(2)):
 v=phi(i,x,y)
 lhs=[sign(x)*phi(i+1,x,y),sign(i-x+y)*phi(i,x,y)]
 rhs=[v*sign(x+y),v*sign(x+y+i)]
 if x:
  lhs.append(phi(i,0,y))
  rhs.append(v*sign(y))
 if y:
  lhs.append(sign(i-x)*phi(i,x,0))
  rhs.append(v)
 assert lhs==rhs
 checks+=len(lhs)
out['cone_coefficients']=checks
print(json.dumps(out,indent=2))

