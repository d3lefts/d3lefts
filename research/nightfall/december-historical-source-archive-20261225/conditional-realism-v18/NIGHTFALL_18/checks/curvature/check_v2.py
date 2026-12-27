#!/usr/bin/env python3
"""Author-side exact algebraic controls. SymPy is used over Q(sqrt(2))."""
import sympy as s
from itertools import product
from fractions import Fraction as F
r=s.sqrt(2); pairs=[(0,1),(0,2),(1,2)]; rows=[]
for i in range(3):
    for sign in (1,-1):
        rows.append([1+int(j==i) for j in range(3)]+[2*sign*int(j==i) for j in range(3)]+[0]*3)
for i,j in pairs:
    rows.append([1+s.Rational(int(k in (i,j)),2) for k in range(3)]+[r*int(k in (i,j)) for k in range(3)]+[int(pair==(i,j)) for pair in pairs])
M=s.Matrix(rows)
assert M.det()==256 and M.rank()==9
# Independent formula inverse, not computed by M.inv().
q=s.symbols('q0:9'); a=[(q[2*i]+q[2*i+1])/2 for i in range(3)]; v=[(q[2*i]-q[2*i+1])/4 for i in range(3)]; h=sum(a)/4
R=s.Matrix([a[i]-h for i in range(3)]+v+[q[6+t]-(a[i]+a[j])/2-r*(v[i]+v[j]) for t,(i,j) in enumerate(pairs)]).jacobian(q)
assert (R*M-s.eye(9)).applyfunc(s.simplify)==s.zeros(9)
assert (M*R-s.eye(9)).applyfunc(s.simplify)==s.zeros(9)
row_bounds=[s.simplify(sum(abs(x) for x in row)) for row in R.tolist()]
assert row_bounds==[s.Rational(5,4)]*3+[s.Rational(1,2)]*3+[1+r]*3
assert s.simplify(sum(abs(x) for x in list(s.ones(1,3)*R[:3,:])))==s.Rational(3,4)
# Attain each componentwise error bound with sign-aligned inputs.
for row in R.tolist()+[list(s.ones(1,3)*R[:3,:])]:
    assert s.simplify(sum(x*s.sign(x) for x in row)-sum(abs(x) for x in row))==0
print('PASS: exact 9x9 determinant 256, both inverse products, ten sharp inverse-row bounds')
# Optical ODE coefficient recursion with fully symbolic 2x2 symmetric T0,T1,T2.
a,b,c,d,e,f,g,h,i=s.symbols('a b c d e f g h i'); T=[s.Matrix([[a,b],[b,c]]),s.Matrix([[d,e],[e,f]]),s.Matrix([[g,h],[h,i]])/2]
J=[s.zeros(2),s.eye(2)]
for n in range(4):
    J.append(-sum((T[k]*J[n-k] for k in range(min(n,2)+1)),s.zeros(2))/((n+2)*(n+1)))
assert J[3]==-T[0]/6 and J[4]==-T[1]/12
assert (J[5]-(T[0]**2/120-T[2]/20)).applyfunc(s.simplify)==s.zeros(2)
z=s.symbols('z'); P=sum((J[k]*z**(k-1) for k in range(1,6)),s.zeros(2)); D=s.Poly(s.expand(P.det()),z)
assert s.expand(D.nth(2)+s.trace(T[0])/6)==0
assert s.expand(D.nth(4).subs({c:-a,f:-d,i:-g})+s.trace(T[0]**2).subs(c,-a)/180)==0
assert (2**4-4)*F(-1,6)==-2 and (2**6-4)*F(-1,180)==F(-1,3)
# Constant tidal model sin(x)*sinh(x)/x^2 through sixth relative order.
x=s.symbols('x'); assert s.series(s.sin(x)*s.sinh(x)/x**2,x,0,8).removeO()==1-x**4/90
print('PASS: symbolic optical Jacobi recursion, trace-free determinant, two-scale coefficients and plane-wave series')
# Off-shell metric directly: Christoffel symbols of exp(2 beta x1) eta,
# constant in coordinates. Compute Ricci via quadratic connection terms.
beta=s.symbols('beta',real=True); eta=s.diag(-1,1,1,1); grad=[0,beta,0,0]; up=list(eta* s.Matrix(grad)); delta=lambda i,j:int(i==j)
G=lambda a,b,c:delta(a,b)*grad[c]+delta(a,c)*grad[b]-eta[b,c]*up[a]
Ric=s.Matrix(4,4,lambda b,d:s.simplify(sum(G(a,a,c)*G(c,d,b)-G(a,d,c)*G(c,a,b) for a,c in product(range(4),repeat=2))))
k=s.Matrix([1,1,0,0]); assert s.simplify((k.T*Ric*k)[0]-2*beta**2)==0
print('PASS: direct constant-connection Ricci countermodel gives 2 b^2')
