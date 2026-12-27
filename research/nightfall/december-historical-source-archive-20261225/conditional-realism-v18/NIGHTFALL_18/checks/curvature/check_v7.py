"""Author-side exact finite algebra for v7 equilibrium and oscillator corrections.
Not a continuum proof or source-algebra realization. Requires SymPy.
"""
import sympy as S
from fractions import Fraction as F
from itertools import product
q=S.Rational
# Ten-observer residual design (symmetric covariant tensor components).
E=S.eye(4); u=E[:,0]; es=[E[:,i] for i in range(1,4)]
frames=[u]+[q(5,4)*u+sgn*q(3,4)*e for e in es for sgn in [1,-1]]+[q(5,4)*u+3*(es[i]+es[j])/(4*S.sqrt(2)) for i in range(3) for j in range(i+1,3)]
slots=[(i,j) for i in range(4) for j in range(i,4)]
M=S.Matrix([[v[i]*v[j]*(1 if i==j else 2) for i,j in slots] for v in frames]); assert M.rank()==10
D=S.Matrix.vstack(*[M.row(i)-M.row(0) for i in range(1,10)]); assert D.rank()==9
assert D*S.Matrix([(-1 if i==0 else 1) if i==j else 0 for i,j in slots])==S.zeros(9,1)
print('PASS: equilibrium rank 10; difference rank 9; metric kernel')
# Angular decomposition, structural coefficient, and fixed-volume substitution.
R,Ruu=S.symbols('R Ruu'); alpha,beta=S.symbols('alpha beta'); assert S.solve([12*alpha-3*beta+q(14,15),6*alpha+q(4,15)],[alpha,beta])=={alpha:-q(2,45),beta:q(2,15)}
assert S.expand(-R/18+2*(R-3*Ruu)/90+(Ruu+R/2)/15)==0
H,s,a=S.symbols('H s a', positive=True); rho=S.symbols('rho')
Vd=4*(S.tanh(H*s)**3/(3*H**3)+H**2*S.tanh(H*s)**5/(10*H**5))
assert S.series(Vd,s,0,6).removeO().expand()==4*s**3/3-q(14,15)*H**2*s**5
assert S.series(4*a**3*(s/(2*a)-S.sin(2*s/a)/4),s,0,6).removeO().expand()==4*s**3/3-4*s**5/(15*a*a)
print('PASS: fixed-volume coefficient, de Sitter and Einstein-static expansions (pi factored out)')
# Probe harmonic coefficients, covariance tables and cutoff counts.
x=S.symbols('x'); p2=(3*x*x-1)/2
assert S.expand(q(75,28)*(x+q(1,5))**2-(1+q(15,14)*x+q(25,14)*p2))==0
assert S.expand(3*x*x-(1+2*p2))==0
for c1,c2,expected in [(F(0),F(0),(F(1),F(1),F(1))),(F(1,3),F(1,7),(F(418,343),F(39,35),F(33,35))),(F(0),F(1,7),(F(1497,1372),F(39,35),F(33,35))),(F(1),F(1),(F(99,49),F(9,5),F(3,5)))]:
 v=1+F(4,5)*c2; cp=1-F(2,5)*c2
 assert (1+F(75,196)*c1+F(125,196)*c2,v,cp)==expected and v+2*cp==3
for L in range(100): assert sum(2*l+1 for l in range(L+1))==(L+1)**2
print('PASS: Legendre coefficients, all benchmark ratios, sum rule, mode counts')
# Symbolic quadrature commutator with unit ladder [a,a†]=1, independent of truncation.
sig,lam,r,nu=S.symbols('sigma lambda r nu',positive=True)
Z=S.Matrix([[S.sqrt(sig)/2,S.sqrt(sig)/2]])
T=S.Matrix([[S.I*S.sqrt(sig)/2,-S.I*S.sqrt(sig)/2]])
J=S.Matrix([[0,1],[-1,0]])
assert S.simplify((Z*J*T.T)[0])==-S.I*sig/2
Xu=Z+T; Xv=-Z+T; assert S.simplify((Xu*J*Xv.T)[0])==-S.I*sig
Ue=Z+S.I*T; Ve=-Z+S.I*T; assert S.simplify((Ue*J*Ve.T)[0])==sig
cov=sig*S.eye(2)/4
A=S.Matrix([[1,1],[-1,1]]); assert A*cov*A.T==sig*S.eye(2)/2
W=S.diag(lam,1/lam)*A*cov*A.T*S.diag(lam,1/lam)
assert S.simplify((S.Matrix([[1,-1]])*W*S.Matrix([[1],[-1]]))[0]/4-sig*(lam**2+lam**-2)/8)==0
D=S.diag(r,1/r); assert S.simplify((D*cov*D.T).det())==sig**2/16
print('PASS: Hermitian CCR, Euclidean ordering, covariance and squeezes')
# thermal moments via generating function, positive occupation constraint.
z=S.symbols('z',positive=True); n=z/(1-z); assert S.simplify(2*n+1-(1+z)/(1-z))==0
for L in (0,1,2,10):
 count=(L+1)**2; assert count*F(1,3)/(1-F(1,3))==F(count,2)
# finite occupation spread witness: exact probability normalization and expected number
for m in (1,2,7,50,500):
 p=[F(1,4)]+[F(3,4*m)]*m; assert sum(p)==1 and sum(p[1:])*4==3
print('PASS: thermal occupation, fixed-energy spreading witness (entropy proof in text)')
# minimization and units: standard deviation scaling and derivative
C,B,M,s=S.symbols('C B M s',positive=True); fn=3*C*s+B/(S.sqrt(M)*s**3); opt=(B/(C*S.sqrt(M)))**q(1,4)
assert S.simplify(S.diff(fn,s).subs(s,opt))==0
assert S.simplify(fn.subs(s,opt)-4*C**q(3,4)*(B/S.sqrt(M))**q(1,4))==0
print('PASS: scale optimum and bound')
