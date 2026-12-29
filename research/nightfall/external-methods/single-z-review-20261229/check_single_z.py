from fractions import Fraction as Q
from random import Random
from math import isqrt
D=10**40
lo,hi=0,D
while hi-lo>1:
    x=(lo+hi)//2
    if 4*x**3+3*x*D**2<D**3:lo=x
    else:hi=x
l,u=Q(lo,D),Q(hi,D)
assert 4*l**3+3*l<1<4*u**3+3*u
assert Q(2,7)<l<u<Q(3,10)
def atan_sum(x,N):return sum((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(N))
L=1+4*l*l+atan_sum(l,48); U=1+4*u*u+atan_sum(u,49)
scale=10**35
low=L.numerator*scale//L.denominator
up=-((-U.numerator*scale)//U.denominator)
assert Q(low,scale)<L<U<Q(up,scale)
assert L*L>2
assert Q(1,9)*(1+1/l**2)<4 # a^2=(1+Y^-2)/9<4
print('Y bracket',lo,hi,'over',D)
print('M bracket',low,up,'over',scale)
# Exact diagonal-slice disjunction and line-width logic.
r=Random(41); checks=0
for _ in range(10000):
    r1,r2,x=[Q(r.randint(-100,100),r.randint(1,20)) for _ in range(3)]
    w=Q(r.randint(1,20),r.randint(1,20))
    coords=((x-r1)/w,(x-r2)/w)
    assert (max(coords)<=1 and max(coords)>=0)==(min(r1,r2)<=x<=min(r1,r2)+w)
    checks+=1
# Independent exact fiber controls: arbitrary hull roofs and nonnegative barriers with real point y.
for _ in range(10000):
    y=Q(r.randrange(101),100); f=y+(1-y)*Q(r.randrange(101),100); g=1-y+y*Q(r.randrange(101),100)
    a=y*Q(r.randrange(101),100); b=(1-y)*Q(r.randrange(101),100)
    w=min(f,1-b)-max(a,1-g)
    assert 0<=w<=f+g-1 and w<=1-a-b
    checks+=1
# Independent exact algebra for the direct Green integral, polynomial identities on rational support values.
for _ in range(10000):
    f,g=Q(r.randrange(101),73),Q(r.randrange(101),83)
    kappa,ell=3*f/4,3*g/4;p,q=1-3*g/2,3*f/2-1
    i=lambda f,k:f*k+(f-1)*(k-1)
    assert i(f,kappa)+i(g,ell)-((f-1)*q-(g-1)*p)==3*(f+g)/4
    assert i(f,Q(1,2))==Q(1,2)
    checks+=1
print(checks,'exact finite algebra controls PASS; geometric general argument in report, not sampling proof')
