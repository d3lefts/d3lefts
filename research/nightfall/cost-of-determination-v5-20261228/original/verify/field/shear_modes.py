"""Exact controls for spatial motion and the local wave action.

These are tests of algebraic identities. No test constructs a continuum
operator, establishes a measure theorem or proves the Baire argument.
"""
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from sympy import Poly, QQ, symbols, expand, diff, Matrix, Rational, integrate

x,y = symbols('x y')
xy = x,y
def pol(f):
    return Poly(f,x,y,domain=QQ)

zero = pol(0)
def strain(f):
    return f.diff(x)*x-f.diff(y)*y

u=x+y
v=1+x
a=((pol(1+u*u),pol(u*v)),(pol(u*v),pol(2+v*v)))
V=pol(1+x-2*y+x*y)
sgn=(1,-1)
b=tuple(tuple(((sgn[i]+sgn[j])*a[i][j]-strain(a[i][j]))*Rational(1,2)
              for j in range(2)) for i in range(2))
assert b[0][0].eval({x:0,y:0}) == 1
assert b[1][1].eval({x:0,y:0}) == -3

def div_op(c,w,f):
    out=w*f
    for i in range(2):
        for j in range(2):
            out-=(c[i][j]*f.diff(xy[j])).diff(xy[i])
    return out

@lru_cache(None)
def A(f):
    return div_op(a,V,f)

@lru_cache(None)
def L(f):
    return div_op(b,strain(V)*Rational(-1,2),f)

def D(t):
    return tuple(strain(f) for f in t)

def H(t):
    q,p=t
    return A(p),-q

def comm(S,T,factor=1):
    @lru_cache(None)
    def result(t):
        st=S(T(t))
        ts=T(S(t))
        return tuple((s-r)*factor for s,r in zip(st,ts))
    return result

R=comm(D,H,Rational(-1,2))
Z=comm(R,H)
test=[pol(1),pol(x),pol(y),pol(x**3+2*y*x),pol(y**3-x),pol(x**4-2*y**4+x*y+1)]
assert any(A(L(t)) != L(A(t)) for t in test)
for q,p in zip(test,reversed(test)):
    assert Z((q,p))==(-L(q),L(p))
    assert R((q,p))==(L(p),zero)
    assert comm(D,H,Rational(1,2))((q,p)) != R((q,p)) or L(p).is_zero
for n in range(1,5):
    for q,p in zip(test,reversed(test)):
        expect=p
        for _ in range(n):
            expect=L(expect)
        assert R((q,p)) == (expect,zero)
    R=comm(Z,R,Rational(-1,2))
def rot(f):
    return f.diff(x)*y-f.diff(y)*x
def lap(f):
    return -f.diff(x).diff(x)-f.diff(y).diff(y)
assert all(rot(lap(f))==lap(rot(f)) for f in test)
print("PASS inhomogeneous elliptic operator, [A,L] nonzero, 24 mixed pairs through power 4, rotation and sign controls")

# Circle. Assemble Fourier quadratic words before commuting with the
# test mode. Represent complex coefficients by multiples of i for J and
# real coefficients for H, after removing one common phase from each row.
def bracket(words,letter,k):
    out={}
    for coeff, (la,ma), (lb,mb) in words:
        for (lc,mc),other in (((la,ma),(lb,mb)),((lb,mb),(la,ma))):
            if lc==letter or mc != k:
                continue
            out[other]=out.get(other,0)+coeff*(1 if lc=="q" else -1)
    return {k:v for k,v in out.items() if v}
def row(tag,m,c):
    return {(tag,m):c} if c else {}
trials=0
for h in range(-6,7):
    J=[]; HH=[]
    for n in range(-12,13):
        m=-h-n
        if abs(m)>12:
            continue
        J.append((m,('p',n),('q',m)))
        HH.append((F(1,2),('p',n),('p',m)))
        HH.append((F(-n*m,2),('q',n),('q',m)))
    for k in range(-6,7):
        z=-h-k
        assert bracket(J,'q',k)==row('q',z,h+k)
        assert bracket(J,'p',k)==row('p',z,k)
        assert bracket(HH,'q',k)==row('p',z,-1)
        assert bracket(HH,'p',k)==row('q',z,k*(h+k))
        trials+=4
print('PASS circle linear actions from quadratic words including zero modes',trials)

# Strip common positive factors hbar/(4 sqrt(|nm|)) from the two
# symmetrized pair coefficients. Unbalance the gradient term for a control.
count=opposite=0
for n,m in product(range(-40,41),repeat=2):
    if not n*m:
        continue
    cJ=abs(n)*m+abs(m)*n
    cH=-abs(n)*abs(m)-n*m
    bad=-abs(n)*abs(m)-2*n*m
    assert (cJ==0)==(cH==0)==(n*m<0)
    if n*m<0:
        opposite+=1
        assert bad!=0
    else:
        assert abs(n+m)==abs(n)+abs(m)
    count+=1
print('PASS signed Fourier pairs',count,'opposite signs',opposite,'unbalanced control breaks all opposite cancellations')

# Pull back by the infinitesimal inverse of a relabelling. Check the
# determinant, signs and the two unequal weights independently by variation.
t=symbols("t")
e=Matrix([x**2+y, y**2+x*y])
g=x**2-y; f=1+y*x
T=Matrix([x,y])-t*e
det=T.jacobian([x,y]).det()
pull=lambda z:z.subs({x:T[0],y:T[1]},simultaneous=True)
transport=lambda z:sum(diff(z,k)*r for k,r in zip((x,y),e))
density=sum(diff(e[j],xy[j]) for j in range(2))
for i,z in [(0,g),(1,f)]:
    got=-diff(pull(z)*det**i,t).subs(t,0)
    assert expand(got-transport(z)-i*density*z)==0
    assert expand(got-transport(z)-(1-i)*density*z)!=0
# An exact nonconstant change of variables on the unit square.
F1=(x+x*x)/2
j=diff(F1,x)
for m in range(1,7):
    q=F1**m
    assert integrate(q*j,(x,0,1))==Rational(1,m+1)
    assert integrate(q,(x,0,1))!=Rational(1,m+1)
print('PASS inverse-frame derivative, paired weights, 6 Jacobian moments, omission control')

