"""Proposed repair of Theorem 8.1(b), conditional on the record specified there.
Uses conformal time and diagonal Bianchi I data. The script checks two reductions
of the Lagrangian, the constrained initial data and regularity of the equations.
No statement about global solutions or the extended canonical record is tested.
"""
from sympy import symbols, Matrix, Rational, diff, factor, simplify, expand, hessian

assert __debug__, "run without -O"

def zero(f):
    assert factor(f) == 0, factor(f)

# Jets b_i in the conformal metric, b_3=-b_1-b_2. Retain the lapse N first.
a, ad, add, N, Nd, M, L, B = symbols("a ad add N Nd M Lambda beta", nonzero=True)
u, w, h = [Matrix(symbols(tag+"1 "+tag+"2")) for tag in ("u", "w", "h")]
dot = lambda x: x.dot(x)+sum(x)**2
U = u/N
W = w/N**2-u*Nd/N**3
u3, w3 = list(U)+[-sum(U)], list(W)+[-sum(W)]
V, A = dot(U),dot(W)
# In the conformal frame H_i = D b_i and D = N^{-1} d/d eta.
# Orthonormal components R_0i0i=-(D H_i+H_i^2), R_ijij=H_i H_j.
r0 = [-w3[i]-u3[i]**2 for i in range(3)]
ri = [-r0[i]+sum(u3[i]*u3[j] for j in range(3) if j!=i) for i in range(3)]
R = -sum(r0)+sum(ri)
Ric2 = sum(r0)**2+sum(x**2 for x in ri)
K = 4*(sum(x**2 for x in r0)+sum((u3[i]*u3[j])**2 for i in range(3) for j in range(i)))
C2 = K-2*Ric2+R**2/3
Euler = K-4*Ric2+R**2
zero(R-V)
zero(Euler-8*sum(w3[i]*u3[(i+1)%3]*u3[(i+2)%3] for i in range(3)))
zero(C2-Euler-2*A-Rational(4,3)*V**2)
# Check the Einstein part before and after the total derivative is removed.
gH = [(ad/(N*a)+r)/a for r in u3]
def dt(f):
    return (diff(f,a)*ad+diff(f,ad)*add+diff(f,N)*Nd
            +sum(diff(f,u[i])*w[i]+diff(f,w[i])*h[i] for i in range(2)))
Rg = 2*sum(dt(x)/(a*N) for x in gH)+sum(x*x for x in gH)+sum(gH)**2
zero(N*a**4*Rg/2-dt(3*a*ad/N)-N*(-3*(ad/N)**2+a*a*V/2))
print("PASS Einstein and Weyl-squared reductions, with Euler and surface terms accounted for")
Lag=N*(-3*M**2*(ad/N)**2-M**2*L*a**4+M**2*a*a*V/2-2*B*A-Rational(4,3)*B*V**2)
# Choose N=1 only after taking the lapse variation.
gauge={N:1,Nd:0}
l=expand(Lag.subs(gauge))
mom=Matrix([diff(l,u[i])-dt(diff(l,w[i])) for i in range(2)])
mom_a=diff(l,ad)
energy=mom_a*ad+u.dot(mom)+sum(x*diff(l,x) for x in w)-l
constraint=(diff(Lag,N)-dt(diff(Lag,Nd))).subs(gauge)
zero(constraint+energy)
v=symbols('v',nonzero=True)
base={u[0]:0,u[1]:0,h[0]:0,h[1]:0}
for sign in [-1,1]:
    data=base|{w[0]:sign*v,w[1]:sign*v}
    for t in mom: zero(t.subs(data))
    zero(mom_a.subs(data)+6*M**2*ad)
    zero(energy.subs(data)+3*M**2*ad**2-M**2*L*a**4+12*B*v**2)
    zero(diff(l,w[0]).subs(data)+sign*12*B*v)
# Independent highest derivatives a'' and b'''' determine the next jet.
zero(diff(l,ad,ad)+6*M**2)
zero(hessian(l,w).det()-48*B**2)
zero((dt(mom_a)-diff(l,a)) +6*M**2*add-4*M**2*L*a**3+M**2*a*dot(u))
print("PASS lapse constraint, equal ordinary momenta and rates, different extra momenta")
print("PASS highest-derivative blocks -6 M^2 and determinant 48 beta^2, scale equation gives R=4 Lambda")
