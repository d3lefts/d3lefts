"""Author-side exact and finite numerical controls for V5.0.
No continuum theorem is certified by these tests. Independent code paths:
Hermite recurrence vs closed tadpole formula; exact formal series vs asymptotic
polynomials; interpolation vs polynomial evaluation; explicit sphere spectrum.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, pi, sqrt, ceil
from functools import lru_cache
import sympy as S
import numpy as np

# h=-2rs x(1+s x^2)^(-r-1), exact rational evaluation and derivatives.
@lru_cache(None)
def h(r,s,x): return -2*r*s*x/(1+s*x*x)**(r+1)
@lru_cache(None)
def hp(r,s,x): return -2*r*s*(1-(2*r+1)*s*x*x)/(1+s*x*x)**(r+2)
@lru_cache(None)
def hpp(r,s,x): return 4*r*s*s*(r+1)*x*(3-(2*r+1)*s*x*x)/(1+s*x*x)**(r+3)
def dd2(r,s,x,y):
    return hp(r,s,x) if x==y else (h(r,s,x)-h(r,s,y))/(x-y)
def direct(r,s,x,y):
    d=dd2(r,s,x,y)
    if d==0: return None
    v=hpp(r,s,x)/2 if x==y else (hp(r,s,x)-d)/(x-y)
    return -v/d
def closed(r,s,x,y):
    if x==y: return -hpp(r,s,x)/(2*hp(r,s,x))
    return 1/(x-y)-hp(r,s,x)/(h(r,s,x)-h(r,s,y))
count=excluded=0
for r,s,x,y in product((3,4,5),(F(1),F(2,3),F(3,2)),map(F,(-5,-2,-1,1,2,5)),map(F,(-8,-5,-2,-1,0,1,2,5,8))):
    d=direct(r,s,x,y)
    if d is None:excluded+=1;continue
    assert d==closed(r,s,x,y)
    if y==0:
        B=F(2*r+1)-F(2*r+2)/(1+s*x*x)
        assert x*d==1+B
    if abs(x)!=abs(y) and dd2(r,s,x,-y)!=0:
        w=(d+direct(r,s,x,-y))/2
        assert w==x/(x*x-y*y)-hp(r,s,x)*h(r,s,x)/(h(r,s,x)**2-h(r,s,y)**2)
    count+=1
print('Exact tadpole and sign-pair checks:',count,'excluded zero denominator:',excluded,flush=True)

# Check formal Taylor series independently, using symbolic rational functions
# at x=1/z or y=1/z. For fixed y!=0 large x, cancellation holds up to 2p.
z=S.symbols('z'); count=0
for r,s,y in product((3,4),(S.Rational(1),S.Rational(3,2)),(S.Rational(1),S.Rational(7,3))):
    X=S.symbols('X'); f=-2*r*s*X/(1+s*X**2)**(r+1); df=S.diff(f,X)
    hx=f.subs(X,1/z); hy=f.subs(X,y); dx=df.subs(X,1/z)
    # algebraic divisibility of difference from polynomial, no numerical series fit
    w=1/(1-y*y*z*z)-dx*hx/(z*(hx*hx-hy*hy))
    num,den=S.fraction(S.cancel(w-sum((y*z)**(2*j) for j in range(2*r+1))))
    assert den.subs(z,0)!=0
    terms=S.Poly(num,z).terms();assert min(i[0][0] for i in terms)>=4*r+2
    # fixed external label x=y, running label lambda=1/z
    hfixed=hy; dfixed=df.subs(X,y)
    wfixed=y*z*z/(y*y*z*z-1)-dfixed*hfixed/(hfixed*hfixed-hx*hx)
    num,den=S.fraction(S.cancel(wfixed+dfixed/hfixed+y*z*z+y**3*z**4))
    assert den.subs(z,0)!=0 and min(i[0][0] for i in S.Poly(num,z).terms())>=6
    count+=1
print('Exact rational asymptotic divisibility controls:',2*count,flush=True)

# Newton/monomial identities for Lagrange weights, and sign-pair parity ladder.
def H(k,xs):
    c=[F(1)]+[F(0)]*k
    for x in xs:
        for j in range(1,k+1):c[j]+=x*c[j-1]
    return c[k]
count=0
for m in range(9):
    for offset in (1,2,5):
        xs=[F((i+1)*offset+2)**-2 for i in range(m+1)]
        a=[]
        for i,x in enumerate(xs):
            v=F(1)
            for j,y in enumerate(xs):
                if i!=j:v*=(-y)/(x-y)
            a.append(v)
        for k in range(m+1):
            assert sum(w*x**k for w,x in zip(a,xs))==int(k==0);count+=1
print('Exact interpolation moment checks:',count,flush=True)
count=0
for k in (2,4,6,8,10):
    for n in (k-1,k):
        for x in (F(-3,2),F(2),F(5,7)):
            for y,u in ((F(2),F(3)),(F(-1,2),F(1,3)),(F(1),F(-1))):
                # confluent length-n divided difference of d/dx x^k
                c=k*comb(k-1,n-1)*x**(k-n)*H(k,(y,u))
                assert c==k*H(k-n,(x,)*n)*H(k,(y,u))
                assert H(k,(y,u))>0
                assert H(k,(y,u))==H(k,(-y,-u))
                count+=1
print('Exact two-loop parity and confluence coefficient checks:',count,flush=True)
for p1,p2,k in product((6,8),(10,12),(0,1,17)):
    h0=F(123,7);u1=h0+(p1+1)*k;u2=h0+(p2+1)*k
    assert ((p2+1)*u1-(p1+1)*u2)/(p2-p1)==h0
print('Exact limiting unknown-kernel removal checks: 12',flush=True)
count=0
for r1,r2,s,k in product((3,4),(5,6),(F(1),F(7,3)),(0,1,17)):
    def factor(r):
        labels=[F(4),F(9),F(15)]
        zs=[x**-2 for x in labels];weights=[]
        for i,z0 in enumerate(zs):
            a=F(1)
            for j,z1 in enumerate(zs):
                if i!=j:a*=(-z1)/(z0-z1)
            weights.append(a)
        return sum(a*(2*r+1-F(2*r+2)/(1+s*x*x)) for a,x in zip(weights,labels))
    b1,b2=factor(r1),factor(r2)
    assert b1!=b2
    truth=F(812,53);U1=truth+b1*k;U2=truth+b2*k
    assert (b2*U1-b1*U2)/(b2-b1)==truth;count+=1
print('Exact finite-label kernel elimination checks:',count,flush=True)
X=S.symbols('X'); count=0
for r,s in product((3,4,5),(F(1),F(3,2))):
    f=-2*r*S.Rational(s)*X/(1+S.Rational(s)*X**2)**(r+1)
    for x in map(F,(-2,-1,0,1,2)):
        assert S.diff(f,X).subs(X,S.Rational(x))==S.Rational(hp(r,s,x))
        assert S.diff(f,X,2).subs(X,S.Rational(x))==S.Rational(hpp(r,s,x));count+=2
print('Independent symbolic derivative checks:',count,flush=True)

# Numerical finite spectral quadrature on actual one-flux S2 x S2 spectra.
# Heat cutoff chosen with exp(-theta lambda^2)<exp(-60) beyond each factor.
# This is an implementation check, not a certified error or continuum proof.
def spectrum(u,v,q,t):
    kmax=ceil(sqrt(60/(u*t)))+2;lmax=ceil(sqrt(60/(v*t)))+2
    ks=np.arange(0 if q else 1,kmax+1,dtype=float);ls=np.arange(1,lmax+1,dtype=float)
    a=u*ks*(ks+q); b=v*ls**2
    mult=np.where(ks==0,q,2*(2*ks+q))[:,None]*(4*ls[None,:])
    lam2=(a[:,None]+b[None,:]).ravel()
    mult=mult.ravel();lam=np.sqrt(lam2)
    wt=mult*np.exp(-t*lam2)
    return lam,wt

def w_scaled(r,s,x,lam):
    # Stable use of the sign-paired rational expression; near x, use exact
    # confluent limit at equality, and long double away from exact equality.
    x=np.longdouble(x);lam=lam.astype(np.longdouble);s=np.longdouble(s)
    hx=-2*r*s*x/(1+s*x*x)**(r+1);hy=-2*r*s*lam/(1+s*lam*lam)**(r+1)
    dx=-2*r*s*(1-(2*r+1)*s*x*x)/(1+s*x*x)**(r+2)
    ddx=4*r*s*s*(r+1)*x*(3-(2*r+1)*s*x*x)/(1+s*x*x)**(r+3)
    equal=np.abs(lam-x)<=1e-14*x
    res=np.empty_like(lam);a=~equal
    res[a]=x*x/(x*x-lam[a]**2)-x*dx*hx/(hx*hx-hy[a]**2)
    # w(x,x)=-h''/(2h'); w(x,-x)=1/(2x)-h'/(2h)
    res[equal]=x*(-ddx/(2*dx)+1/(2*x)-dx/(2*hx))/2
    return res

def estimate(u,v,q,t):
    lam,wt=spectrum(u,v,q,t); m=2
    labels=[]
    for c in (1.,1.7,2.9):
        ell=ceil(c/t/sqrt(v))
        labels.append(sqrt(v*ell**2+(0 if q else u)))
    z=np.array(labels,dtype=np.longdouble)**-2
    alpha=np.array([np.prod([-z[j]/(z[i]-z[j]) for j in range(3) if i!=j]) for i in range(3)])
    vals=np.array([np.sum(w_scaled(3,pi,x,lam)*wt,dtype=np.longdouble) for x in labels])
    return float(alpha@vals),float(np.sum(wt,dtype=np.longdouble))
print('Finite numerical charged quadrature (m=2, beta=1; not interval-certified):',flush=True)
for t in (.04,.02,.01,.005,.0025):
    contrasts=[];err=[]
    for u,v in ((2.,18/19),(3.,12/19)):
        hq,exactq=estimate(u,v,1,t);h0,exact0=estimate(u,v,0,t)
        contrasts.append(hq-h0);err.extend((abs(hq-exactq),abs(h0-exact0)))
    print(f't={t:.4g} max |Hhat-H|={max(err):.9g} charge A={contrasts[0]:.9g} B={contrasts[1]:.9g} gap={contrasts[1]-contrasts[0]:.9g}',flush=True)
    assert max(err)<.2
assert abs(contrasts[1]-contrasts[0]-95/108)<.03
print('PASS: author-side algebra and finite spectral checks',flush=True)
