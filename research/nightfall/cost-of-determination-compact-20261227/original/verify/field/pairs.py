"""Independent exact matrix audit. No interpolation or moment decoder is used to test injectivity."""
from itertools import combinations,product
from math import comb
import sympy as s
assert __debug__
def test_matrix(J,G,j):
    # Form all observable coefficient rows on the signal basis and a separate
    # nuisance per pair. Project by a cross product, including both signs.
    blocks=[]
    for i in range(0,J.cols,2):
        x,y=G[:,i],G[:,i+1]
        R=x*J[:,i+1].T-y*J[:,i].T
        if j is not None:
            assert j.cross(j)==s.zeros(3,1)
            R=s.Matrix.hstack(*(j.cross(R[:,k]) for k in range(J.rows)))
        blocks.append(R)
    return s.Matrix.vstack(*blocks)
def build(r):
    d=comb(r+3,3); k=d//2+1
    t=list(range(k))
    w=[(-1)**i*comb(k-1,i) for i in t]
    G=s.zeros(3,2*k); U=s.zeros(2*k,2)
    for i in t:
        G[:,2*i]=s.Matrix([-i,1,0]);G[:,2*i+1]=s.Matrix([-i*i,0,1])
        U[2*i,:]=s.Matrix([[w[i],w[i]*i]])
        U[2*i+1,1]=-w[i]
    assert G*U==s.zeros(3,2)
    # Extend the three prescribed gradient rows by pivoting among null vectors.
    A=s.Matrix.vstack(G,*(v.T for v in U.T.nullspace()))
    J=A[list(A.T.rref()[1]),:]
    assert J.rank()==d and J*U==s.zeros(d,2)
    return J,G,t
def exact_rank(A):
    return A.to_DM().to_field().rank()
def trial(r):
    J,G,T=build(r);d=J.rows
    W=[(i,k) for i,k in combinations(T,2)]
    checks=[]
    for i,k in W:
        checks.append(s.Matrix([i*k,-(i+k),1]))
    checks.extend(s.Matrix([-i,1,0]) for i in T)
    checks.extend([None,s.Matrix([1,0,0]),s.Matrix([1,2,3])])
    for j in checks:
        M=test_matrix(J,G,j)
        assert exact_rank(M)==d,(r,j)
    # Remove one pair, then take the first remaining gradient as nuisance.
    for i in T:
        sel=[k for k in range(J.cols) if k//2!=i]
        A=test_matrix(J[:,sel],G[:,sel],G[:,sel[0]])
        assert exact_rank(A)<d
        if i==0:
            v=A.nullspace()[0]
            assert v!=s.zeros(d,1) and A*v==s.zeros(A.rows,1)
    print(f'PASS r={r}, d={d}: {len(W)} double planes, {len(T)} single planes, 3 other cases, {len(T)} deletion controls')
for r in (1,3): trial(r)
# Independent affine chart construction uses coordinate values (not a quotient lift).
for p in [(0,0,0),(4,-5,9),(s.Rational(5,11),0,-3)]:
    G=s.Matrix([[1,-1,0,0,-1,-1],[1,0,1,0,1,0],[0,1,0,1,0,1]])
    J=G.col_join(s.Matrix([[0,-1,0,0,0,1]])+s.Matrix([p])*G)
    for v in product(range(-2,3),repeat=3):
        if v==(0,0,0): continue
        assert exact_rank(test_matrix(J,G,s.Matrix(v)))==4
print('PASS 372 chart and direction tests with explicit affine profiles')
# Compare two orders using an exact linear expansion of the varied product
# 4(H+tB)(j+tX). Subtract the constant continuation at the test point.
h,b,z,c,t=s.symbols('h b z c t')
j=s.Matrix(s.symbols("j:3")); X=s.Matrix(s.symbols("x:3"))
D=s.Matrix([1,0,0]);F=s.Matrix(s.symbols('F:3'))
for u in [s.Matrix(v) for v in [(1,0,0),(1,1,0),(1,0,1)]]:
    data=z*(F.dot(u)+t*c)+4*(h+t*b)*(j+t*X).dot(u)*D.dot(u)
    assert s.expand(s.diff(data,t).subs(t,0)-z*c-4*(h*X+b*j).dot(u))==0
print('PASS constant subtraction and three squared lengths')
# A polynomial pair with coincident normals cannot yield full rank.
G=s.Matrix([[1,-1,0,0,0,0],[1,0,1,0,1,0],[0,1,0,1,0,1]])
J=G.col_join(s.Matrix([[0,-1,0,0,0,1]]))
assert exact_rank(test_matrix(J,G,s.Matrix([0,1,0])))<4
print('PASS repeated-plane control')

