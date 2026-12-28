"""Scope controls for 14.4, 25.3 and 39.3. Exact arithmetic only.
These finite models do not certify infinite-dimensional local transport.
"""
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
from sympy import Matrix, ones, zeros

if not __debug__: raise SystemExit('Assertions must be enabled')
rng=Random(61227)

# The separate one-block example is checked in verify/checks/memory.py.
for m in range(1,1001):
    b=5*m+1
    assert (7+3*(m-1)<=b)==(m>=2)
print('14.4 internal support estimate: first valid m=2, checked 1..1000')

# A supplementary check of the elementary two-term cutoff. Include every
# signed reduced rational in a height box and raise it to several powers.
count=0
for b in sorted({Fraction(i,j) for i in range(-16,17) for j in range(1,17)}-{0,1,-1}):
    for n in range(1,13):
        gamma=b**n
        den=gamma.denominator
        bound=max(abs(gamma.numerator),den)
        vals={den*b**j for j in range(1,n+1)}
        assert len(vals)==n and all(t.denominator==1 and abs(t)<=bound for t in vals)
        assert n<=2*bound+1
        count+=1
print('14.1 rational binomial power tests:',count)

# Fix one permitted input (all zero). In each product experiment represent
# every failing input by the subset of observations on which it differs.
# By translations preserving each sum this tests every permitted transcript.
terms=plans=0
for R in range(4):
    for radix in (2,3,4):
        n=3*R
        bad=set()
        for w in product(range(radix),repeat=2*R):
            obs=[(x,y,int((x+y)%radix!=0)) for x,y in zip(w[::2],w[1::2])]
            if any(z for x,y,z in obs):
                bad.add(sum((a!=0)<<i for i,a in enumerate(sum(obs,()))))
        sound=[]
        for mask in range(1<<n):
            accept=all(mask&change for change in bad)
            digits=[(mask>>(3*i))&7 for i in range(R)]
            assert accept==all(x>=4 or x==3 for x in digits)
            if accept:sound.append(mask)
            terms+=1
        for trial in range(12):
            prices=[rng.randrange(8) for _ in range(n)]
            if trial==0:prices=[0]*n
            base=[x+y for x,y in zip(prices[0::3],prices[1::3])]
            diff=sorted(d-c for d,c in zip(prices[2::3],base))
            costs=[(m.bit_count(),sum(a for i,a in enumerate(prices) if (m>>i)&1)) for m in sound]
            for slots in range(2*R+3):
                brute=min((b for a,b in costs if a<=slots),default=None)
                formula=min((sum(base)+sum(diff[:k]) for k in range(max(0,2*R-slots),R+1)),default=None)
                assert brute==formula
                plans+=1
assert 1+0==1 and (0+0)%2==0 and (0+1)%2!=0
print('25.3 transcript masks:',terms,'slot and price cases:',plans,'including ties and empty batches')

# A cycle with a nonuniform fixed volume. The edge field can have circulation.
# Applying a gradient advance translates the mean-zero potential by the profile
# modulo its weighted mean. A scalar coordinate r is sampled as f(r)=r+r^3.
cases=0
for n in range(3,10):
    D=zeros(n)
    for i in range(n):D[i,i]=-1;D[i,(i+1)%n]=1
    G=Matrix.diag(*range(1,n+1))
    vol=Matrix([[i+2 for i in range(n)]])
    e=ones(n,1)
    mean=lambda v: (vol*v)[0]/(vol*e)[0]
    L=D.T*G*D
    K=L.row_join(vol.T).col_join(vol.row_join(zeros(1))).inv()
    def theta(a):
        return (K*(D.T*G*a).col_join(zeros(1)))[:n,:]
    def U(z,v):
        return (z[0]+D*v,z[1]+mean(v))
    def rep(z):
        return U(z,-theta(z[0]))
    def corrected(z):
        return theta(z[0])+e*rep(z)[1]
    def fullrep(z):
        return U(z,-corrected(z))
    def reading(z):
        return z[1]+z[1]**3
    for step in range(16):
        a=Matrix([rng.randint(-4,4) for _ in range(n)])
        z=(a,step-1)
        q=Matrix([rng.randint(-8,8) for _ in range(n)])
        for v in (q, q-e*mean(q),e):
            w=U(z,v)
            assert mean(theta(a))==0
            assert theta(w[0])-theta(a)==v-e*mean(v)
            assert rep(w)==U(rep(z),e*mean(v))
            assert (rep(z)==rep(w))==(mean(v)==0)
            assert U(rep(z),theta(a))==z
            assert corrected(w)==corrected(z)+v and fullrep(z)==fullrep(w)
            assert reading(fullrep(z))==0
            cases+=1
    z=(zeros(n,1),0)
    assert theta(U(z,e)[0])==zeros(n,1) and reading(rep(U(z,e)))!=reading(rep(z))
print('39.3 weighted cycle profiles:',cases,'including constant and mean-zero tests and scalar correction')

