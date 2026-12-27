"""Independent symbolic check of Schwarzschild graph-tilt observability.
Uses no source text or numerical samples. Sympy 1.14.0.
"""
import sympy as s
from itertools import product
M,r,theta=s.symbols('M r theta', positive=True)
T,phi=s.symbols('T phi', real=True)
f=1-2*M/r; v=s.sqrt(2*M/r)
a=s.symbols('a', real=True, nonzero=True)
# Schwarzschild -> ingoing PG chart, on f != 0; result extends to r=2M.
static=s.diag(-f,1/f,r*r,r*r*s.sin(theta)**2)
J=s.Matrix([[1,-v/f,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]])
g=s.simplify(J.T*static*J)
expected=s.Matrix([[-f,v,0,0],[v,1,0,0],[0,0,r*r,0],[0,0,0,r*r*s.sin(theta)**2]])
assert (g-expected).applyfunc(s.simplify)==s.zeros(4)
g=expected
assert s.simplify(g.det()+r**4*s.sin(theta)**2)==0
# Proper-time comoving label rho=T+2r^(3/2)/(3sqrt(2M)). dr=v(d rho-dT)
L=s.Matrix([[1,0,0,0],[-v,v,0,0],[0,0,1,0],[0,0,0,1]])
gL=s.simplify(L.T*g*L)
assert (gL-s.diag(-1,2*M/r,r*r,r*r*s.sin(theta)**2)).applyfunc(s.simplify)==s.zeros(4)
# Radial graph q(a), fixed event: three slopes reconstruct the coefficients.
def graph(G,a): return s.simplify((s.Matrix([a,1,0,0]).T*G*s.Matrix([a,1,0,0]))[0])
for G in [g,gL]:
 q0=graph(G,0); qp=graph(G,a); qm=graph(G,-a)
 assert s.simplify((qp-qm)/(4*a)-G[0,1])==0
 assert s.simplify((qp+qm-2*q0)/(2*a*a)-G[0,0])==0
 assert s.simplify(q0-G[1,1])==0
N=s.diff(graph(g,a),a).subs(a,0)/2
assert s.simplify(r*N*N/2-M)==0
assert s.simplify(graph(gL,a).subs(r,2*M)-(1-a*a))==0
# Killing surface gravity in the regular PG chart.
x=(T,r,theta,phi); gi=s.simplify(g.inv()); Gamma={}
for i,j,k in product(range(4),repeat=3):
 Gamma[i,j,k]=s.simplify(sum(gi[i,l]*(s.diff(g[l,k],x[j])+s.diff(g[l,j],x[k])-s.diff(g[j,k],x[l])) for l in range(4))/2)
assert s.simplify(Gamma[0,0,0].subs(r,2*M)-1/(4*M))==0
assert all(s.simplify(Gamma[i,0,0].subs(r,2*M))==0 for i in (1,2,3))
# Ricci in PG (full symbolic components). Kretschmann using diagonal static chart,
# which has the same curvature invariant on the exterior.
def curvature(G):
 inv=s.simplify(G.inv()); Gm={}
 for i,j,k in product(range(4),repeat=3):
  Gm[i,j,k]=s.simplify(sum(inv[i,l]*(s.diff(G[l,k],x[j])+s.diff(G[l,j],x[k])-s.diff(G[j,k],x[l])) for l in range(4))/2)
 R={}
 for i,j,k,l in product(range(4),repeat=4):
  z=s.simplify(s.diff(Gm[i,l,j],x[k])-s.diff(Gm[i,k,j],x[l])+sum(Gm[i,k,p]*Gm[p,l,j]-Gm[i,l,p]*Gm[p,k,j] for p in range(4)))
  if z!=0:R[i,j,k,l]=z
 ric=s.Matrix(4,4,lambda j,l:s.simplify(sum(R.get((i,j,i,l),0) for i in range(4))))
 assert ric==s.zeros(4)
 return R,inv
curvature(g)
R,inv=curvature(static)
kretsch=s.simplify(sum(static[i,i]**2*inv[i,i]*inv[j,j]*inv[k,k]*inv[l,l]*z**2 for (i,j,k,l),z in R.items()))
assert s.simplify(kretsch-48*M**2/r**6)==0
assert s.simplify(kretsch.subs(r,2*M)-s.Rational(3,4)/M**4)==0
print('Sympy',s.__version__)
print('PASS: exact PG and comoving metric transforms; regular determinant; three-slope graph inversion; mass recovery from tilt; horizon spacelike graph criterion; Killing surface gravity; Ricci flatness in PG and static charts; Kretschmann invariant.')
print('Kretschmann =',kretsch,'; horizon value =',s.simplify(kretsch.subs(r,2*M)))
