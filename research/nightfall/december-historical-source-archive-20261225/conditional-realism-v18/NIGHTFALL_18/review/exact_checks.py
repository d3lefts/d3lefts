"""Referee's exact finite checks for Conditional Realism v12.
No imports from the manuscript. Run with Python 3 and SymPy, with assertions on.
"""
from fractions import Fraction
from itertools import product, combinations, combinations_with_replacement as multisets
import sympy as s
assert __debug__, "run without -O"
def zero(f):
    assert s.simplify(f)==0, f

# Proposition 6.4 and Theorem 7.1. Test all ordered pairs of basis gradients.
def tilt(d):
    T=s.Matrix(d,d,s.symbols("x:"+str(d*d)))
    tests=[]
    I=s.eye(d)
    for a,b in product(range(d),repeat=2):
        p,q=I[:,a],I[:,b]
        X=T*q*p.T-T*p*q.T
        tests.extend(X+X.T)
    A,_=s.linear_eq_to_matrix(tests,list(T))
    assert A.nullspace()==[s.Matrix(list(I))]
    # Choose j along last axis. Project J(a,b) to j-perp, including
    # a final basis jet with zero gradient. Every other zero-gradient
    # direction enters exactly as the last one.
    w=s.Matrix(s.symbols('w:'+str(d+1)))
    P=I.row_join(s.zeros(d,1))
    jac=[]
    for i,j in combinations(range(d+1),2):
        jac.extend((P[:,i]*w[j]-P[:,j]*w[i])[:d-1,:])
    J,_=s.linear_eq_to_matrix(jac,list(w))
    return A.rank(),J.rank()
assert tilt(3)==(8,4)
assert tilt(2)==(3,2)
print("PASS tilt: only scalar matrices. Jacobi projected to j-perp has rank 4/4 in 3D, 2/3 in 2D")

# Theorem 6.5. Whole space of symmetric fourth forms vanishing at
# (kk^T,kk^T,A,B) for all k and all symmetric A,B. Sparse elimination over Q.
def forms(d):
    pairs=list(multisets(range(d),2))
    m=len(pairs)
    cols={x:i for i,x in enumerate(multisets(range(m),4))}
    piv={}
    for a,b in multisets(range(m),2):
        polys={}
        for i,j in multisets(range(m),2):
            k=tuple(sorted(pairs[i]+pairs[j]))
            col=cols[tuple(sorted([i,j,a,b]))]
            polys.setdefault(k,{})[col]=Fraction(1 if i==j else 2)
        for row in polys.values():
            while row:
                pivot=min(row)
                c=row[pivot]
                if pivot not in piv:
                    piv[pivot]={i:f/c for i,f in row.items()}
                    break
                for i,f in piv[pivot].items():
                    row[i]=row.get(i,0)-c*f
                    if row[i]==0: del row[i]
    return len(cols),len(piv)
for d,expected in [(3,(126,126)),(4,(715,714))]:
    v=forms(d)
    assert v==expected
    print(f"PASS d={d}: fourth forms rank {v[1]}/{v[0]}, nullity {v[0]-v[1]}")

# 7.3(a): domain check. Use a symbol e<0 and work on y>e^2 for H_-.
e,y=s.symbols('e y',real=True)
for b in (1,-1):
    H=-s.sqrt(b*(e**2-y))
    He,Hy=s.diff(H,e),s.diff(H,y)
    zero(He**2+2*Hy*(H-2*y*Hy))
    zero(2*H*Hy+b)
print("PASS both local clock branches solve (7.2), h_tt=-1 on the rest branch and +1 on the other")

# 14.7: density in units of nu_* and chemical potential in units of mu_*.
r=s.symbols('r',positive=True)
mu=s.exp(2-4/(1+r))
csq=s.factor(r*s.diff(mu,r)/mu)
n=r/(2*mu)
zero(csq-4*r/(1+r)**2)
zero(1-csq-((r-1)/(r+1))**2)
zero(s.diff(n,r)-(r-1)**2/(2*mu*(r+1)**2))
zero(s.diff(n,r).subs(r,1))
zero(s.diff(mu**2,r).subs(r,1)-2)
zero(s.limit((r-1)**2*s.diff(mu**2,r)/s.diff(n,r),r,1)-16)
eps=s.symbols('epsilon',positive=True)
reg=mu**(1-eps)
zero(r*s.diff(reg,r)/reg-(1-eps)*csq)
print("PASS isolated luminal density: n'(1)=0, (mu^2)'(1)=2, v'' ~ 16/(r-1)^2. Regularization check passed")

# 13.1: record=id. Dynamics rho -> exp(-it<Z>Z) rho exp(+it<Z>Z)
# forms a semigroup because <Z> is conserved. Mixture of |0> and |+>.
Z=s.diag(1,-1)
def evo(R,t):
    z=(Z*R).trace()
    U=s.diag(s.exp(-s.I*t*z),s.exp(s.I*t*z))
    return s.simplify(U*R*U.H)
A=s.diag(1,0); B=s.ones(2)/2; C=(A+B)/2
assert evo(evo(C,s.pi/2),s.pi/2)==evo(C,s.pi)
assert evo(C,s.pi)!=(evo(A,s.pi)+evo(B,s.pi))/2
print("PASS autonomy and path independence coexist with non-affine dynamics if respect for mixtures is removed")

# 15.2: construct full Schur matrices directly from binary instruments.
# Fix the two real components. At each site the coherence is the product
# of its two amplitudes. No division by ellipse width or sign(0).
R=s.Rational
def channel(x,z,first,sg):
    X,Y=(x,z) if first==1 else (z,x)
    t=s.sqrt(1-X**2)
    out=s.zeros(4)
    for l in (1,-1):
        u=s.sqrt((1+l*t)/2)
        v=(-1 if X<0 else 1)*s.sqrt((1-l*t)/2)
        f=Y+s.I*l*sg*s.sqrt(1-Y**2)
        a,b=s.Matrix([u,v]),s.Matrix([f,1])
        d=s.kronecker_product(a,b) if first==1 else s.kronecker_product(b,a)
        out+=d*d.H
    return s.simplify(out)
def checked(M):
    PT=s.Matrix(4,4,lambda i,j:M[2*(i//2)+j%2,2*(j//2)+i%2])
    for K in (M,PT):
        assert K==K.H and K.diagonal()==s.ones(1,4)
        for r0 in range(1,5):
            for S in combinations(range(4),r0):
                assert s.simplify(K.extract(S,S).det())>=0
def verify(x,z,w):
    width=s.sqrt((1-x**2)*(1-z**2))
    Ch=sum((p*channel(x,z,f,g) for p,f,g in zip(w,[1,1,2,2],[1,-1,1,-1])),s.zeros(4))
    a=x+s.I*width*(w[2]-w[3])
    b=z+s.I*width*(w[0]-w[1])
    assert [Ch[0,2],Ch[1,3],Ch[0,1],Ch[2,3]]==[a,s.conjugate(a),b,s.conjugate(b)]
    checked(Ch)
weights=[[R(1,4)]*4,[R(3,4),0,R(1,4),0],[0,R(2,5),R(3,5),0],[R(1,8),R(2,8),R(4,8),R(1,8)]]
states=[(0,0),(1,R(3,5)),(-1,1),(0,R(3,5)),(R(-3,5),R(5,13))]
for u,v in states:
    for w in weights: verify(s.Integer(u) if isinstance(u,int) else u,s.sympify(v),w)
print("PASS 20 exact channel data sets, including degenerate edges. All 600 principal minors nonnegative")

# An auxiliary action for the classical fluid. X is fixed when varying n,h,r.
# Work at positive h. The two auxiliary variables are h and r.
m,h,X=s.symbols('n h X',positive=True)
rho=s.Function('rho')(r)
F=m*(X-h**2)+r*h-rho
mu=rho.diff(r)
csq=r*mu.diff(r)/mu
stationary={m:r/(2*mu),h:mu,X:mu**2}
for v in (m,h,r):
    zero(F.diff(v).subs(stationary))
zero((F-(r*mu-rho)).subs(stationary))
zero((2*m*X-(r*mu)).subs(stationary))
zero(s.hessian(F,(h,r)).det().subs(stationary)-(csq-1))
zero(s.hessian(F,(m,h,r)).det().subs(stationary)-4*mu**2*mu.diff(r))
print("PASS classical auxiliary action, pressure, enthalpy and Hessian determinants")

# Decompose the trace-free part of R_i0j0, with the manuscript's sign for Ricci.
# Independent algebra test on general 3x3 symmetric tensors.
def sym3(prefix):
    a,b,c,d,e,f=s.symbols(prefix+':6')
    return s.Matrix([[a,b,c],[b,d,e],[c,e,f]])
def tf(T):
    return T-s.eye(3)*s.trace(T)/3
Stress=sym3('S')
E=tf(sym3('E'))
kappa,R00,R4,scalar=s.symbols('kappa R00 R4 scalar')
Ric_ij=kappa*Stress+scalar*s.eye(3)
R_i0j0=E+(R00*s.eye(3)-Ric_ij)/2+s.eye(3)*R4/6
for t in tf(-R_i0j0)+E-kappa*tf(Stress)/2: zero(t)
print("PASS Ricci correction to the trace-free relative acceleration with anisotropic stress")
