"""Verify ordered Taylor coefficients from canonical equations, without using
the bracket to generate the simulated field response. Exact on spatial germs.
In this check q,p,phi,pi are varied before evaluating the flat record.
"""
import sympy as s
X,Y,Z=xyz=s.symbols('X Y Z')
j=s.Matrix([-1,0,1])
E=s.eye(3)
g=s.Rational(1,2)
M=j*j.T+j.dot(j)*E/2
def D(f):
    return s.Matrix([s.diff(f,t) for t in xyz])
def adv(V,f):
    return sum((V[i]*s.diff(f,t) for i,t in enumerate(xyz)),s.zeros(*f.shape) if isinstance(f,s.MatrixBase) else s.S.Zero)
def divergence(A):
    return s.Matrix([sum(s.diff(A[i,k],xyz[k]) for k in range(3)) for i in range(3)])
def simp(w):
    return tuple(s.expand(a) if not isinstance(a,s.MatrixBase) else a.applyfunc(s.expand) for a in w)
def field(n):
    # q-dot=nq+Lie_V q, p-dot=-n*(partial H/partial q at fixed j)+Lie_V p
    # phi-dot=V.grad phi, pi-dot=div(V pi)
    V=n*j
    L=V.jacobian(xyz)
    return simp((n*E+L+L.T,n*(E+g*M),V.dot(j),L.trace()))
def linear(n,tangent):
    # derivative at q=I,p=0,phi=Z-X,pi=1. Momentum is a contravariant density.
    q,p,f,h=tangent
    r=q.trace()/2
    cov=-2*divergence(p)+h*j+D(f)
    con=cov-q*j
    dy=j.dot(cov+con)
    dV=n*(con-r*j)
    dL=dV.jacobian(xyz)
    V=n*j
    L=V.jacobian(xyz)
    dq=n*q+adv(V,q)+L.T*q+q*L+dL+dL.T
    dM=con*j.T+j*con.T+dy*E/2-j.dot(j)*q/2
    dp=n*(-p+r*E-q+g*(dM-r*M))+adv(V,p)-L*p-p*L.T+L.trace()*p
    df=adv(V,f)+dV.dot(j)
    dh=adv(V,h)+L.trace()*h+dL.trace()
    return simp((dq,dp,df,dh))
rows=[]
for i,(n,m) in enumerate([(Y-t*X,Z-t*t*X+t) for t in (-1,0,1)]+
                         [(1+X*Y+Z**2,Y*Z-X**2+2),(X+Y,X+Y)]):
    # Compute the direct m,n minus n,m coefficient on each of the basic fields.
    v=simp(tuple(a-b for a,b in zip(linear(n,field(m)),linear(m,field(n)))))
    # After applying the identical new advance, the symmetric second derivative
    # in the two first-order tangents cancels. Only this differential remains.
    T=(linear(X,v)[0]-X*linear(s.S.One,v)[0]).applyfunc(s.expand)
    # Independent prediction from the derived commutator formula, Appendix C.
    zeta=n*D(m)-m*D(n)
    # For general profiles include the divergence of the shift derivative of W.
    shift=-3*zeta-j*j.dot(zeta)
    b=-g*(3*g*zeta.dot(j)+shift.jacobian(xyz).trace())
    def A(f):return -6*j.dot(D(f))
    c=g*(D(n)*A(m)-D(m)*A(n))+b*j
    pred=2*(D(X)*c.T+c*D(X).T)
    assert (T-pred).applyfunc(s.expand)==s.zeros(3),(i,T,pred)
    if i<3:
        assert T!=s.zeros(3)
        rows.append(T.subs(dict.fromkeys(xyz,0)))
    if i==4: assert T==s.zeros(3)
print('PASS 5 full polynomial tensors from the canonical equations, including the non-affine pair and null control')
for r in rows:print(r.tolist())
