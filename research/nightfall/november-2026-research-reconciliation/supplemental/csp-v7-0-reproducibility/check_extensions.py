"""Exact checks of selected v3/v4 extension identities; not a continuum proof."""
import sympy as S
from fractions import Fraction as F
# General symmetric screen matrices with independent affine jets.
a,b,c,d,e,f,h,i,j=S.symbols('a b c d e f h i j')
T=S.Matrix([[a,b],[b,c]]); U=S.Matrix([[d,e],[e,f]]); V=S.Matrix([[h,i],[i,j]])
r=S.symbols('r'); I=S.eye(2)
J=I-r**2*T/6-r**3*U/12+r**4*(T*T/120-V/40)
trace=S.trace(T); W=T-trace*I/2; D=S.trace(W*W)
poly=S.Poly(S.expand(J.det()),r)
assert S.expand(poly.nth(2)+trace/6)==0
assert S.expand(poly.nth(3)+S.trace(U)/12)==0
assert S.expand(poly.nth(4)-trace**2/90+S.trace(V)/40+D/180)==0
# Wang Eq. (48), fixed duration d=4, D_Wang^2=4 E^2.
dim=4
coef=F(14*dim**2-32*dim-4-12,360*(dim-1)*(dim+1))
assert coef==F(2,135) and 60*4*coef==F(32,9)
# Constant curvature diamond: exact Taylor coefficients.
H=S.symbols('H'); lam=S.symbols('Lambda')
assert S.series(S.tanh(H*r)**2/H**2,r,0,8).removeO().expand().subs(H**4,lam**2/9).subs(H**2,lam/3).expand()==r**2-2*lam*r**4/9+17*lam**2*r**6/405
# Exact scalar coefficient and off-shell null correction, including area error factors.
assert F(64-4,180)==F(1,3) and 3*(128+4)==396
assert F(16-4,12)==1 and F(32+4,12)==3
# Harmonic dimension and frame bound.
assert sum(2*l+1 for l in range(5))==25
assert 1+8*2==17 and 1+8*3>=20
print('PASS: off-shell symmetric optical determinant; Wang Eq.48 coefficient; de Sitter expansion; scale factors; dimension arithmetic')
