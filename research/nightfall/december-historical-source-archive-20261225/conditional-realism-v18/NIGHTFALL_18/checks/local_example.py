"""Flat spatial germ with nonzero bracket, shift and nuisance.
Compute the variation of the coordinate volume by the divergence of
the shift field and trace derivative. Decode using the measured tensor,
including both degenerate outer pairs.
"""
from sympy import Matrix, Rational as Q, symbols, solve, eye, diff
X,Y,Z=symbols("X Y Z")
coords=(X,Y,Z)
def D(f):return Matrix([diff(f,t) for t in coords])
j=Matrix([-1,0,1])
g=Q(1,2)
p1,p2,p3,E=symbols("p1 p2 p3 E")
J=Matrix([p1,p2,p3])
U=2*g*(E-g*J.dot(J))*J
record={E:-2,p1:-1,p2:0,p3:1}
alpha=2*g*U.subs(record)
r=Matrix(symbols("a0:4"))
def u(f):
    return r[0]*f+Matrix(list(r)[1:]).dot(D(f))
eqs=[]; extras=[]
for t in [-1,0,1]:
    n=Y-t*X;m=Z-t*t*X+t
    zeta=n*D(m)-m*D(n)
    density=U.dot(zeta)
    V=Matrix([density.diff(x).subs(record) for x in J])
    shift=V.jacobian(Matrix(coords))
    qvar=eye(3)*density.diff(E).subs(record)+shift+shift.T
    nuisance=-g*qvar.trace()/2
    assert (nuisance+3*g**2*zeta.dot(j)).expand()==0
    # Functional derivative of W after displacing momentum.
    def A(f):
        return 2*U.subs(record).dot(D(f))
    dJ=D(n)*A(m)-D(m)*A(n)
    Nvar=2*(nuisance*j+g*dJ)
    tilt=D(X)
    tensor=tilt*Nvar.T+Nvar*tilt.T
    ds=[Matrix(u) for u in [(1,0,0),(1,1,0),(1,0,1)]]
    q=[(v.T*tensor*v)[0]/4 for v in ds]
    C=Matrix([q[0],q[1]-q[0],q[2]-q[0]])
    eqs.extend(j.cross(C-u(m)*D(n)+u(n)*D(m)))
    extras.append(nuisance.subs({X:0,Y:0,Z:0}))
origin={X:0,Y:0,Z:0}
sol=solve([a.subs(origin) for a in eqs],list(r),dict=True)
expected={k:v for k,v in zip(r,[0,*alpha])}
assert sol==[expected] and extras==[Q(3,4),0,Q(3,4)]
assert all(a.subs(expected).expand()==0 for a in eqs)
print("PASS actual clock law: unprojected terms",extras,"recovered signal",sol)
print("PASS all coordinate polynomial residuals vanish")

