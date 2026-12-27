"""Independent algebra for the positive-density cone and finite-sector identities.
Py/SymPy only. No differential-equation existence assertion is tested here."""
import sympy as s
from itertools import product,combinations
from math import factorial
def eq(name,d):
    assert s.simplify(s.factor(d))==0,(name,d)
    print('PASS',name)
n,v,mu,sigma,p=s.symbols('n v mu sigma p',positive=True)
g=1/s.sqrt(1-v**2)
a=n*g
b=n*mu*g**2*v
E=n*mu*g**2-p
def dn(f):return s.diff(f,n)+s.diff(f,mu)*mu*sigma/n+s.diff(f,p)*sigma*mu
def J(f):
    return s.Matrix([[dn(w),s.diff(w,v)] for w in (f,b)])
eq('energy cone gap',(E-b)*(1+v)-(n*mu-p-p*v))
eq('primitive chart',J(a).det()-n*mu*g**5*(1-sigma*v**2))
eq('energy chart',J(E).det()-n*mu**2*g**4*(1-sigma*v**2))
R=s.Matrix([[dn(E),s.diff(E,v)]])*J(a).inv()
eq('dE/da',R[0]-mu/g)
eq('dE/db',R[1]-v)
eq('clock law', (g/mu)**2+1/(a*mu**2)*(-a-b**2/(a*mu**2)))
eq('inverse root',n*mu-p+b**2/(E+p)-E)
eq('pressure derivative threshold',1-b**2*sigma/(E+p)**2-(1-v**2*sigma))
x,y,z,t=s.symbols('x y z t')
A=s.Matrix([[sigma*t,sigma*x,sigma*y,sigma*z],[sigma*x,t,0,0],[sigma*y,0,t,0],[sigma*z,0,0,t]])
eq('acoustic determinant',A.det()-sigma*t**2*(t**2-sigma*(x*x+y*y+z*z)))
k,K,L,R0,pi=s.symbols('k K L R pi')
P=-k*s.eye(3)/K
eg=2*K*(s.trace(P**2)-s.trace(P)**2/2)-R0/(2*K)+L/K
eq('constant expansion curved slice',eg+pi**2/2-((L-3*k*k-R0/2)/K+pi**2/2))
# Superluminal fold and zero sound Jordan control. 
assert s.simplify(J(E).det().subs({sigma:4,v:s.Rational(1,2)}))==0
D=s.Matrix([[0,1],[0,0]])
assert D.rank()==1 and D**2==s.zeros(2)
print('PASS fold and Jordan controls')
# A finite orbit chart with nonconstant transverse two-form.
q1,q2,p1,p2=s.symbols('q1 q2 p1 p2')
Q1=q1
Q2=q2+p1**2*p2
JJ=s.Matrix([Q1,Q2,p1,p2]).jacobian([q1,q2,p1,p2])
omega=s.Matrix([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]])
assert (JJ.T*omega*JJ-omega)[2,3].expand()==2*p1*p2
assert (JJ.T*omega*JJ).det()==1
print('PASS pullback canonical sign and nondegeneracy')
# Binomial Moyal product in two modes. Evaluate both orders before subtraction.
def term(f,h,r):
    out=0
    for word in product(range(4),repeat=r):
        vals=[q1,q2,p1,p2]; first=f; second=h
        for u in word:
            first=s.diff(first,vals[u])
            second=s.diff(second,vals[(u+2)%4])*(-1 if u>=2 else 1)
            if not first or not second:break
        out+=first*second
    return s.expand((s.I/2)**r*out/factorial(r))
def comm(f,h,r):return s.simplify((term(f,h,r)-term(h,f,r))/s.I)
j=q1*(1+p1*p2)+q2*p1**2+p1**2*p2
F=p1**3+p1*p2**2
metric=(q1*p2+q2*p1)**3
assert comm(j,p1,1)==1+p1*p2 and comm(j,p2,1)==p1**2
assert comm(j,F,1)==s.expand((1+p1*p2)*(3*p1**2+p2**2)+2*p1**3*p2)
for r in (3,5):
    assert comm(j,F,r)==0 and comm(metric,p2,r)==0
assert comm(metric,p2,1)==s.expand(s.diff(metric,q2)) or s.expand(comm(metric,p2,1)-s.diff(metric,q2))==0
assert comm(q1**3,p1**3,3)!=0
print('PASS Moyal coefficients, metric translation and non-affine negative control')
# Gradient obstruction in a 1D analogue on (-1,1). Weight -h=1.
# Use polynomials vanishing at the boundary and an orthogonal displacement.
f1=1-x*x; f2=x*f1; extra=x*x*f1
def dot(f,h):return s.integrate((1-x*x)*s.diff(f,x)*s.diff(h,x),(x,-1,1))
basis=[f1,f2]
G=s.Matrix([[dot(f,h) for f in basis] for h in basis])
coeff=G.inv()*s.Matrix([dot(f,extra) for f in basis])
missing=extra-sum(c*f for c,f in zip(coeff,basis))
assert all(dot(f,missing)==0 for f in basis) and dot(missing,extra)>0
print('PASS outside-span witness, residual',dot(missing,extra))
# Shifted forward probes, all triples of seven nodes and double-exceptional directions.
nodes=list(range(-3,4));cols=[]
for T in nodes:
    n=s.Matrix([6,-T,1,0]); m=s.Matrix([20+T,-T*T,0,1])
    cols.append((n,m))
assert s.Matrix.hstack(*(c for a in cols for c in a)).rank()==4
count=0
for indices in combinations(range(len(nodes)),3):
    for a,b in combinations(indices,2):
        u,w=nodes[a],nodes[b]
        line=s.Matrix([u*w,-u-w,1])
        M=[]
        for i in indices:
            n,m=cols[i]
            B=n[1:,:]*m.T-m[1:,:]*n.T
            M.append(s.Matrix.hstack(*(line.cross(B[:,j]) for j in range(4))))
        assert s.Matrix.vstack(*M).rank()==4
        count+=1
print('PASS',count,'positive-offset triple/intersection cases in one four-profile span')
