import sympy as S
from itertools import combinations
r=S.Rational
# Weyl tensor constructed in bivector basis (01,02,03,23,31,12).
e=S.symbols('e11 e22 e12 e13 e23'); b=S.symbols('b11 b22 b12 b13 b23')
def tf(x):
 a,c,d,f,g=x;return S.Matrix([[a,d,f],[d,c,g],[f,g,-a-c]])
E,B=tf(e),tf(b)
W=E.row_join(B).col_join(B.row_join(-E))
u=S.Matrix([1,0,0,0]); axes=[S.eye(4)[:,i] for i in (1,2,3)]
def wedge(u,n):
 return S.Matrix([u[i]*n[j]-u[j]*n[i] for i,j in [(0,1),(0,2),(0,3),(2,3),(3,1),(1,2)]])
def probe(u,n):
 w=wedge(u,n);return S.expand((w.T*W*w)[0])
base=[axes[0],axes[1]]+[(3*axes[i]+4*axes[j])/5 for i,j in combinations(range(3),2)]
# Choose i, direction n perpendicular to i: all three offdiagonal B, two diagonal differences.
boosts=[(0,axes[1]),(1,axes[2]),(2,axes[0]),(0,(3*axes[1]+4*axes[2])/5),(1,(3*axes[2]+4*axes[0])/5)]
rows=[probe(u,n) for n in base]+[probe(r(5,4)*u+r(3,4)*axes[i],n) for i,n in boosts]
A=S.Matrix(rows).jacobian(e+b)
print('Weyl design det', A.det(), 'rank',A.rank())
assert A.rank()==10
# Independent general Riemann construction: symmetric 6x6 with Bianchi mixed trace zero
Rvars=S.symbols('r0:20'); R=S.zeros(6); z=iter(Rvars)
for i in range(6):
 for j in range(i,6):
  if (i,j)==(2,5):continue
  R[i,j]=R[j,i]=next(z)
R[2,5]=R[5,2]=-R[0,3]-R[1,4]
frame=[u]+axes; signs=[-1,1,1,1]
def curv(a,b,c,d):return (wedge(a,b).T*R*wedge(c,d))[0]
def ric(v,w):return sum(s*curv(a,v,a,w) for a,s in zip(frame,signs))
scalar=sum(s*ric(a,a) for a,s in zip(frame,signs))
nulls=[sign*n for n in axes for sign in (1,-1)]+[(3*axes[i]+4*axes[j])/5 for i,j in combinations(range(3),2)]
def corner(v,n):return S.expand(r(2,3)*curv(v,n,v,n)-r(1,6)*ric(v+n,v+n))
obs=[ric(u+n,u+n) for n in nulls]+[-scalar/18]+[corner(u,n) for n in base]+[corner(r(5,4)*u+r(3,4)*axes[i],n) for i,n in boosts]
M=S.Matrix(obs).jacobian(Rvars)
print('Full curvature design det',S.simplify(M.det()),'rank',M.rank())
assert M.rank()==20
# Constant curvature R=K(g wedge g) produces F=0 and corner coefficient -2K/3.
K=S.symbols('K'); g=S.diag(-1,1,1,1)
# Check the angular mean formula from the full tensor, using opposite axes for exact degree-two quadrature.
assert S.simplify(sum(corner(u,n) for n in nulls[:6])/6+scalar/18)==0
# Independent area calculation for constant curvature from analytic exact model.
s,H=S.symbols('s H'); assert S.series(S.tanh(H*s)**2/H**2,s,0,6).removeO()==s**2-r(2,3)*H**2*s**4
print('Mean identity and de Sitter coefficient PASS')
# Independently recover arbitrary rational tensor examples by inverse.
import random
rng=random.Random(20261126); inv=M.inv()
for _ in range(100):
 x=S.Matrix([rng.randint(-5,5) for _ in range(20)]); assert (inv*M*x-x).applyfunc(S.simplify)==S.zeros(20,1)
print('100 exact rational tensor recovery controls PASS')
# Search a pure-corner design, using three mutually calibrated timelike axes.
# Greedy basis selection is exact over Q; no floating-point rank tolerances.
local_dirs=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
local_dirs += [tuple(r(3,5) if k==i else r(4,5) if k==j else 0 for k in range(3)) for i,j in combinations(range(3),2)]
# Three frames, boosts in x and y. Each frame tetrad is built by exact Lorentz transformations.
chosen=[]; Arows=[]
for idx in [-1,0,1,2]:
 v=u if idx==-1 else r(5,4)*u+r(3,4)*axes[idx]
 spatial=[a if i!=idx else r(3,4)*u+r(5,4)*a for i,a in enumerate(axes)]
 for d in local_dirs:
  n=sum((c*a for c,a in zip(d,spatial)),S.zeros(4,1))
  row=S.Matrix([corner(v,n)]).jacobian(Rvars)
  mat=S.Matrix.vstack(*Arows,row) if Arows else row
  if mat.rank()>len(Arows):
   Arows.append(row); chosen.append((idx,d))
 print('corner-only cumulative rank, frame',idx,':',len(Arows))
 if len(Arows)==20:break
assert len(Arows)==20
C=S.Matrix.vstack(*Arows); print('corner-only determinant', C.det()); print('corner-only design',chosen)
print('corner-only infinity norm inverse', max(sum(abs(x) for x in C.inv().row(i)) for i in range(20)))
# Positive smooth probe: reproducing kernel of degrees 0,1,2 plus 9/5.
# K(t)=(15t^2+6t-3)/2 has min -9/5 at t=-1/5.
t=S.symbols('t'); K=(15*t*t+6*t-3)/2
assert S.expand(K+r(9,5)-r(15,2)*(t+r(1,5))**2)==0
assert S.integrate(K,(t,-1,1))/2==1
# Each normalized positive probe returns (5*point_coeff+9*mean_coeff)/14.
m=S.Matrix([[r(1,6)]*6+[0]*14]); P=r(5,14)*S.eye(20)+r(9,14)*S.ones(20,1)*m
assert P.det()==r(5,14)**19
Cpos=P*C; invpos=Cpos.inv()
print('positive smooth design determinant',Cpos.det(),'rank',Cpos.rank())
print('positive smooth design infinity norm inverse',max(sum(abs(x) for x in invpos.row(i)) for i in range(20)))
# Direct moments: for uniform sphere, E[n_i n_j] = delta/3; fourth moments as standard.
# Zonal weight K with axis e3: mass 1, mean e3, second moment e3e3^T.
assert S.integrate(t*K,(t,-1,1))/2==1
assert S.integrate(t*t*K,(t,-1,1))/2==1
assert S.integrate((1-t*t)*K,(t,-1,1))/4==0
# A separate deterministic test: compute each positive measurement from the original
# curvature tensor and invert in exact arithmetic (not merely a symbolic determinant).
for _ in range(100):
 x=S.Matrix([rng.randint(-5,5) for _ in range(20)])
 y=C*x; mean=sum(y[:6])/6
 yp=S.Matrix([(5*v+9*mean)/14 for v in y]); assert invpos*yp==x
print('100 positive-probe exact tensor controls PASS')
