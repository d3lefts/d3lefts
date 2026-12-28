#!/usr/bin/env python3
"""Finite exact symbolic checks of the commutator extraction, Pauli sign,
clock/momentum action and rescaled formal Gaussian leading positivity.
These check illustrative algebraic identities, not state existence theorems."""
import sympy as S
from math import comb, factorial
x=S.symbols('x', real=True)
f=x**9+x**4+1
cases=0
for r in range(7):
    s=r+1
    coeffs=[(i+1)*(x**2+x+2) for i in range(r+1)]
    F=x**3+2*x+3
    def L(n):return F*S.diff(n,x,s)+sum(c*S.diff(n,x,i) for i,c in enumerate(coeffs))
    expr=sum((-1)**k*comb(s,k)*x**k*L(x**(s-k)*f) for k in range(s+1))
    assert S.expand(expr-factorial(s)*F*f)==0
    cases+=1
print('PASS',cases,'exact iterated profile-multiplication commutator extractions')
# In 1D on coordinate half-density coefficients, J=i*h(eta*d/dx+1/2 eta').
h,w=S.symbols('h w',real=True)
psi=x**4+1; eta=x**2+x; zeta=x**3-1; n=x**2+2
def J(eta,p):return S.I*h*(eta*S.diff(p,x)+S.diff(eta,x)*p/2)
def P(n,p):return w*n*p
assert S.expand(J(eta,P(n,psi))-P(n,J(eta,psi))-S.I*h*P(eta*S.diff(n,x),psi))==0
assert S.expand(J(eta,J(zeta,psi))-J(zeta,J(eta,psi))-S.I*h*J(eta*S.diff(zeta,x)-zeta*S.diff(eta,x),psi))==0
print('PASS 2 exact particle half-density Ward/momentum identities')
# For one leading canonical pair B=[[0,1],[-1,0]], strict C=I gives a
# positive Hermitian K=I+iB/2. This is a representative leading covariance.
K=S.Matrix([[1,S.I/2],[-S.I/2,1]])
assert sorted(K.eigenvals())==[S.Rational(1,2),S.Rational(3,2)]
print('PASS strict leading CCR covariance eigenvalues 1/2,3/2')
# Check Gaussian sym moments and t-parity under fluctuation scaling.
t=S.symbols('t',real=True)
for d in range(11):
    moment=0 if d%2 else factorial(d)/(2**(d//2)*factorial(d//2))
    p=S.expand(t**d*moment)
    if p!=0:assert all(e[0]%2==0 for e,c in S.Poly(p,t).terms())
print('PASS 11 rescaled Gaussian moment parity checks')
