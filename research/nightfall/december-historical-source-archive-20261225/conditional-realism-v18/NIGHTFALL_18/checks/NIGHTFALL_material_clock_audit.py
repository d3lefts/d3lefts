#!/usr/bin/env python3
"""Symbolic verification of the material-clock correspondence (author-side check)."""
import sympy as sp
nu, s, v, m = sp.symbols('nu s v m', positive=True)
rho = sp.Function('rho')(nu)
mu = sp.diff(rho, nu)
p = nu*mu-rho
gamma = 1/sp.sqrt(1-v**2)
P = s*nu*gamma
I = s*nu*mu*gamma**2*v
F = s*(nu*mu*gamma**2-p)
def eq(label, expr):
    ans = sp.simplify(sp.factor(expr))
    assert ans == 0, (label, ans)
    print("PASS",label)
for x in (nu, v, s):
    eq("energy first differential: "+str(x),
       sp.diff(F,x)-(mu/gamma*sp.diff(P,x)+v*sp.diff(I,x)-p*sp.diff(s,x)))
eq("closure PDE",
   (gamma/mu)**2 + 2/(2*P*mu**2)*(-P-2*I**2/(2*P*mu**2)))
eq("density Euler",F-(P*mu/gamma+I*v-s*p))
rhof=(F-v*I)/s
eq("recovered rest density",rhof-rho)
for x in (nu,v,s):
    eq("recovered first law: "+str(x),sp.diff(rhof,x)-mu*sp.diff(P/(s*gamma),x))
A=sp.Matrix([P/s,I/s]).jacobian([nu,v])
cs=nu*sp.diff(mu,nu)/mu
eq("primitive-conserved Jacobian",A.det()-nu*mu*gamma**5*(1-cs*v**2))
eq("dust dispersion", (F**2-m**2*P**2-I**2).subs(rho,m*nu).doit())
# Square-root identity for stiff case, check without assuming a simplifier's radical branch choice
fs=F.subs(rho,nu**2/2).doit()
isq=(I**2).subs(rho,nu**2/2).doit()
eq("stiff clock positive square root",fs**2-isq-s**2*nu**4/4)
eq("stiff clock momentum",P**2-s*(s*nu**2/2+fs))
print("13 exact symbolic identities passed.")

