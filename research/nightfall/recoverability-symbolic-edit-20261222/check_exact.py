"""Independent exact rational coefficient checks for the flagship extension."""
import sympy as s
from itertools import combinations, product
from math import comb
import json
def exps(n,d):
    if n==1: return [(d,)]
    return [(i,)+tail for i in range(d+1) for tail in exps(n-1,d-i)]
def mon(z,e): return s.prod(x**k for x,k in zip(z,e))
a,b,c,u,v=s.symbols('a b c u v')
z=s.symbols('z0:5')
# Witnesses independently checked by substitution into every affine plane;
# scale to integer coefficients, then normalize after restriction.
f4=3*z[0]**2*z[1]*z[2]-3*z[0]**2*z[1]*z[3]-3*z[0]**2*z[2]**2+4*z[0]**2*z[2]*z[3]-z[0]**2*z[3]**2-3*z[0]*z[1]**2*z[2]+3*z[0]*z[1]**2*z[3]+3*z[0]*z[1]*z[2]**2-4*z[0]*z[1]*z[2]*z[3]+z[0]*z[1]*z[3]**2
f5=-2*z[0]**2*z[1]+6*z[0]**2*z[2]-6*z[0]**2*z[3]+2*z[0]**2*z[4]-7*z[0]*z[1]*z[2]+24*z[0]*z[1]*z[3]-15*z[0]*z[1]*z[4]-15*z[0]*z[2]*z[3]+16*z[0]*z[2]*z[4]-3*z[0]*z[3]*z[4]
checks=0
for P,F in [(4,f4),(5,f5)]:
    for i,j in product(range(P),range(3)):
        vals=[u*t**j+(v if t==i else 0) for t in range(P)]
        assert s.expand(F.subs(dict(zip(z[:P],vals)),simultaneous=True))==0
        checks+=1
    h=s.expand(F.subs(dict(zip(z[:P],[a+b*t+c*t*t for t in range(P)])),simultaneous=True))
    assert s.expand(h-(a*a*(b*b+6*b*c+5*c*c) if P==4 else 12*a*b*c))==0
# Exact full rank at degree 3 for the P=4 union: homogeneous ideal has no lower terms.
E=exps(4,3); rows=[]
for i,j in product(range(4),range(3)):
    vals=[u*t**j+(v if t==i else 0) for t in range(4)]
    pol=[s.Poly(mon(vals,e),u,v) for e in E]
    rows.extend([[q.coeff_monomial(u**l*v**(3-l)) for q in pol] for l in range(4)])
M=s.Matrix(rows)
piv=list(M.T.rref()[1])
assert len(piv)==len(E)==20
minor=M[piv,:].det()
assert minor!=0
# Squarefree product basis: choose p-1 vanishing evaluations, test diagonal
# evaluation certificate for every degree-r squarefree product.
basis_cases=0; basis_pairs=0
for p,r in product(range(1,5),range(1,5)):
    P=p+r-1
    subsets=list(combinations(range(P),r))
    assert len(subsets)==comb(p+r-1,r)
    for selected in subsets:
        complement=set(range(P))-set(selected)
        # evaluate polynomial having simple roots at excluded nodes
        vals=[s.prod(t-k for k in complement) for t in range(P)]
        for other in subsets:
            value=s.prod(vals[t] for t in other)
            assert (value!=0)==(selected==other)
            basis_pairs+=1
    basis_cases+=1
print(json.dumps(dict(plane_substitution_checks=checks,p4_cubic_constraint_rows=len(rows),p4_cubic_rank=len(piv),p4_cubic_minor_rows=piv,p4_cubic_minor_determinant=str(minor),point_basis_parameter_cases=basis_cases,point_basis_pair_checks=basis_pairs,p4_order=4,p5_order=3,scope="exact rational witnesses and linear algebra; author-side proof, no Lean or independent human review"),sort_keys=True))
