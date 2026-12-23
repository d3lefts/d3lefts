"""Author-side exact controls; not a proof of genericity or of physical quantization.
Run with Python 3 and assertions enabled. No external dependencies.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import factorial
from functools import lru_cache

# Independent coefficient method for confluent derivatives: expand h(a+z)
# via binomial series of (1+s(a+z)^2)^(-r-1), not symbolic differentiation.
def mul(a,b,m):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(m+1)]

def hcoef(a,s,r,m):
    den=1+s*a*a
    z=([Q(0),2*s*a/den,s/den]+[Q(0)]*m)[:m+1]
    power=[Q(1)]+[Q(0)]*m
    series=power[:]; c=Q(1)
    for j in range(1,m+1):
        power=mul(power,z,m); c*=Q(-r-j,j)
        series=[x+c*y for x,y in zip(series,power)]
    return -2*r*s*(a*series[m]+(series[m-1] if m else 0))/den**(r+1)

@lru_cache(None)
def dd(xs,s,r):
    xs=tuple(sorted(xs))
    if xs[0]==xs[-1]: return hcoef(xs[0],s,r,len(xs)-1)
    return (dd(xs[1:],s,r)-dd(xs[:-1],s,r))/(xs[-1]-xs[0])

def h(a,s,r): return -2*r*s*a/(1+s*a*a)**(r+1)

vals=tuple(map(Q,range(-3,4)))
pairs=loops=excluded=0
for r,s in product((3,4,5),(Q(1,9),Q(1,7),Q(1,2),Q(1),Q(2))):
    for a,b in combinations_with_replacement(vals,2):
        actual=dd((a,b),s,r)
        if a!=b: expected=(h(a,s,r)-h(b,s,r))/(a-b)
        else: expected=-2*r*s*(1-(2*r+1)*s*a*a)/(1+s*a*a)**(r+2)
        assert actual==expected
        if a==b==0: assert actual==-2*r*s
        pairs+=1
    for x,y,k in product(vals,repeat=3):
        a,b=dd((x,k),s,r),dd((y,k),s,r)
        if a==0 or b==0: excluded+=1; continue
        X,Y=-1/a,-1/b
        d=lambda *args: dd(tuple(args),s,r)
        lhs=d(x,x,k)*X-d(y,y,k)*Y
        rhs=(x-y)*(d(x,y,y,k)*Y+d(x,y,k)**2*X*Y+d(x,x,y,k)*X)
        assert lhs==rhs
        loops+=1
# Gamma moments for integer shape r, and exact noise-weight constants.
for r in range(3,101):
    assert Q(factorial(r-3),factorial(r-1))==Q(1,(r-1)*(r-2))
    assert Q(factorial(r-2),factorial(r-1))==Q(1,r-1)
assert (1+Q(6,4)+Q(8,16))/3==1
assert 2*2+Q(2,4)==Q(9,2)
# Compute branch difference from tensor invariants, in units of pi^2 and volume.
kappa,b=Q(4,5),Q(1,2)
def density(u,v,eta):
    R=2*(u+v); ric=2*(u*u+v*v); riem=4*(u*u+v*v)
    F=b*b*(u*u+v*v)
    # multiply neutral a4 density by 6 pi^2 at q=1; use raw spin formula
    neutral=Q(6,16*360)*(5*R*R-8*ric-7*riem)
    return -R/(2*kappa)+F/2+(1-eta)*neutral
for eta,expected in [(Q(0),Q(-7,20)),(Q(1),Q(-1,8)),(Q(2),Q(1,10)),(Q(14,9),Q(0))]:
    assert density(Q(1),Q(4),eta)-density(Q(2),Q(2),eta)==expected
alpha=Q(-3,160)
assert 1/(kappa*(b*b+8*alpha/3))==Q(25,4)
assert 1/(kappa*(b*b+8*(1-Q(9,4))*alpha/3))==4
print(f'{pairs} exact pair comparisons; {loops} rational-filter one-loop identities; {excluded} excluded zero denominators; 196 gamma moment controls; 2 relative-noise constants; 6 selector checks; all passed.')
