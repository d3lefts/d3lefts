"""Adversarial controls for finite clocks and full PSD lifts. Exact arithmetic."""
from itertools import product,combinations
import sympy as s
I=s.I
X=s.Matrix([[0,1],[1,0]])
Y=s.Matrix([[0,-I],[I,0]])
Z=s.diag(1,-1)
X1,X2=-I*X,-I*Z
# Derivatives at zero of arcs with a positive first leg, no negative experimental time.
def arc(A,B,u,v):
    U=u*s.eye(2)+v*A
    return (U*B*U.H-B).reshape(4,1)
Q=s.sqrt(2)/2
T=s.Matrix.hstack(*(arc(A,B,u,v) for A,B in [(X1,X2),(X2,X1)] for u,v in [(Q,Q),(0,1)]))
assert T.rank()==3
R=s.diag(1,0,0,0)
S=s.diag(s.Rational(1,2),0,s.Rational(1,2),0)
assert R[:2,:2]+R[2:,2:]==S[:2,:2]+S[2:,2:]
assert s.trace(R*R)!=s.trace(S*S)
print('PASS positive-word arc span and same-linear-record purity control')
# Work in unnormalized 1 direction. Find real cross columns by solving the original
# partially specified 3x3 PSD problem's necessary null equations, no d_i formulas.
one=s.ones(3,1)
L=s.Matrix([[1,-1,0],[0,1,-1]])
U=L.col_join(one.T)
B=U.inv()
x,y=s.symbols('x y',real=True)
def test(c,p):
    beta=s.Matrix([[0,c[0],c[1]],[c[0],0,c[2]],[c[1],c[2],0]])
    cuts=[]
    for k in range(3):
        E=s.diag(*[int(j==k) for j in range(3)])
        cuts.append(E*beta-beta*E)
    cuts.append(s.zeros(3))
    w=max(c)-min(c)
    C=s.diag(p,s.Rational(w*w,p))
    eqs=[]
    for A in cuts:
        for u in (C+I*L*A*L.T).nullspace():
            term=(u.H*(s.Matrix([x,y])+I*L*A*one))[0]
            eqs.extend(term.as_real_imag())
    sol=s.linsolve(eqs,(x,y))
    if sol==s.EmptySet:return False
    a,b=next(iter(sol))
    assert a.is_number and b.is_number
    # Deliberately large but finite unmeasured variance. Verify ALL principal minors.
    V=B*s.Matrix([[C[0,0],0,a],[0,C[1,1],b],[a,b,100000]])*B.T
    assert L*V*L.T==C
    for A in cuts:
        Z=V+I*A
        for size in [1,2,3]:
            for J in combinations(range(3),size):
                assert s.expand(Z.extract(J,J).det())>=0,(p,c,J,Z)
    return True
n=k=0
for c in product(range(1,5),repeat=3):
    for p in [1,2,3,4]:
        yes=test(c,p)
        assert yes==(len(set(c))==3),(c,p,yes)
        n+=1
        k+=int(yes)
print('PASS',n,'candidate boundary covariances:',k,'exact PSD lifts,',n-k,'inconsistent cut equations')
