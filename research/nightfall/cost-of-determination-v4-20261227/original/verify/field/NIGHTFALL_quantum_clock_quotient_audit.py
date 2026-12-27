#!/usr/bin/env python3
"""Exact Pauli-basis check of the maximal closed record example."""
import sympy as sp
I=sp.eye(2)
X=sp.Matrix([[0,1],[1,0]])
Y=sp.Matrix([[0,-sp.I],[sp.I,0]])
Z=sp.diag(1,-1)
names=['I','X','Y','Z']
basis=[sp.kronecker_product(a,b) for a in [I,X,Y,Z] for b in [I,X,Y,Z]]
labels=[a+b for a in names for b in names]
H1=sp.kronecker_product(X,I)+sp.kronecker_product(I,Z)
H2=sp.kronecker_product(Z,I)+2*sp.kronecker_product(I,Z)
def rep(H):
    return sp.Matrix(16,16,lambda i,j: sp.simplify(sp.trace(basis[i]*sp.I*(H*basis[j]-basis[j]*H))/4))
L1,L2=rep(H1),rep(H2)
C=L1*L2-L2*L1
def closure(V):
    # V is a basis matrix with 16 rows; compute V ∩ ker C ∩ L_i^{-1} V repeatedly
    ns=(C*V).nullspace()
    V=V*sp.Matrix.hstack(*ns)
    while True:
        # W spans orthogonal complement of V for real Pauli coordinates
        W=sp.Matrix.hstack(*V.T.nullspace())
        M=(W.T*L1*V).col_join(W.T*L2*V)
        K=sp.Matrix.hstack(*M.nullspace())
        if K.cols==V.cols:return V
        V=V*K
V=closure(sp.eye(16))
assert V.cols==4
assert V.row_join(sp.eye(16)[:,0:4]).rank()==4
print("PASS full 16-dimensional record reduces exactly to four B-Paulis")
S=sp.eye(16)[:,0].row_join(sp.eye(16)[:,1])
U=closure(S)
assert U.cols==1 and U.row_join(sp.eye(16)[:,0]).rank()==1
print("PASS incomplete {I,X_B} record loses X_B because its Y_B rotation was unrecorded")
assert H1*H2-H2*H1 != sp.zeros(4)
print("PASS microscopic clock energies do not commute")
assert (L1*L2-L2*L1)*V==sp.zeros(16,4)
print("PASS induced clock generators commute on the closed record")

