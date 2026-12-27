"""Exact spot-check of Remark 2.10 and Question 11.1 in Recoverability v7.
PDF SHA256: 38df563139f0f520991321004e7dbe74c02c0b8eaffcde86565af2bb5130f208
Usage: python3 recoverability_v7_intermediate_deficit_audit.py  (SymPy required)
The exact proof is independent of the Groebner computation; see the referee report.
"""
import sympy as s
a,b,c,d,T=s.symbols("a b c d T")
z=[a,a+b,a+2*b+c,a+3*b+d]
g=b-a**2
variables=(c,d,b,a)
ideals=[]
for erased in range(4):
    i,j,k=[q for q in range(4) if q!=erased]
    B=s.expand((z[j]-z[i])/(j-i))
    A=s.expand(z[i]-i*B)
    ideals.append([s.expand(B-A**2),s.expand(z[k]-A-k*B)])
def intersect(A,B):
    G=s.groebner([T*x for x in A]+[(1-T)*x for x in B],T,*variables,order="lex",domain=s.QQ)
    return [p.as_expr() for p in G.polys if not p.as_expr().has(T)]
I=ideals[0]
for J in ideals[1:]:
    I=intersect(I,J)
restricted=s.groebner([s.expand(f.subs({c:0,d:0})) for f in I],b,a,order="lex",domain=s.QQ)
assert list(restricted)==[s.expand(g**2)]
# Two disjoint interpolation pairs: one remains after any one edit.
F=s.expand((z[1]-z[0]-z[0]**2)*(z[3]-z[2]-(3*z[2]-2*z[3])**2))
for i,J in enumerate(ideals):
    G=s.groebner(J,*variables,order="lex",domain=s.QQ)
    assert G.reduce(F)[1]==0,i
assert s.expand(F.subs({c:0,d:0})-g**2)==0
print("PASS: all four ideal memberships of explicit product certificate")
print("PASS: exact restricted intersection ideal =",list(restricted))
print("Therefore e_2 = 2 alpha, and v7's parabola example has optimal orders (alpha,2 alpha,6 alpha).")
