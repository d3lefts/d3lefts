"""Elementary controls for finite Laurent recurrences and specialization.
Not a verification of the automorphic geometry in Liu 2612.0205."""
from itertools import product,combinations_with_replacement
from fractions import Fraction
# Characteristic zero: Newton identities recover elementary coefficients
# from the power traces; compare with direct polynomial multiplication.
cases=0
for n in range(1,7):
 for roots in combinations_with_replacement(range(-3,4),n):
  p=[0]+[sum(a**k for a in roots) for k in range(1,n+1)]
  e=[1]
  for k in range(1,n+1):
   e.append(Fraction(sum((-1)**(i-1)*e[k-i]*p[i] for i in range(1,k+1)),k))
  direct=[1]
  for a in roots:
   direct=[direct[i] if i<len(direct) else 0 for i in range(len(direct)+1)]
   for i in range(len(direct)-1,0,-1):direct[i]-=a*direct[i-1]
  assert direct==[(-1)**k*v for k,v in enumerate(e)]
  cases+=1
print('Newton reconstruction',cases)
# In characteristic p all traces of two distinct semisimple diagonal tuples
# can coincide. These are negative controls for any trace-only inference.
for p in [2,3,5,7,11]:
 a=[0]*p;b=[1]*p
 assert all(sum(x**k for x in a)%p==sum(x**k for x in b)%p for k in range(1,30))
 assert 0!=1  # determinants of zero and identity
print('positive-characteristic trace-only counterexamples',5)
# Monic integer recurrence with unit constant coefficient. Extend initial
# d values forward AND backward without introducing denominators.
count=0
for d in range(1,5):
 for tail in product(range(-2,3),repeat=d-1):
  for c0 in [-1,1]:
   coeff=[c0,*tail,1]
   for init in product(range(-1,2),repeat=d):
    a=dict(enumerate(init))
    for i in range(d,10):
     a[i]=-sum(coeff[j]*a[i-d+j] for j in range(d))
    for i in range(-1,-9,-1):
     a[i]=-c0*sum(coeff[j]*a[i+j] for j in range(1,d+1))
    assert all(sum(coeff[j]*a[i+j] for j in range(d+1))==0 for i in range(-8,10-d))
    count+=1
print('two-sided integral recurrence controls',count)
# A generic full-rank minor can vanish on the special fiber:
# multiplication by (t-1) has zero kernel generically but full kernel at t=1.
for x in [-3,-2,-1,2,3,4]:
 assert Fraction(1,x-1)*(x-1)==1
assert (1-1)*0==(1-1)*1==0
print('singular specialization negative control PASS')
