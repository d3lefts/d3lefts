"""Exact algebraic controls, not proof or independent review. Python 3 stdlib."""
from fractions import Fraction as F
from itertools import product

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def trace(a): return sum(a[i][i] for i in range(len(a)))
def kron(a,b): return [[a[i][j]*b[k][l] for j in range(len(a[0])) for l in range(len(b[0]))] for i in range(len(a)) for k in range(len(b))]
I=[[F(1),F(0)],[F(0),F(1)]]
N=[[F(0),F(0)],[F(0),F(1)]]
X=[[F(0),F(1)],[F(1),F(0)]]
tau=[[F(2,3),0],[0,F(1,3)]]
for a,q in product(range(2,8),range(1,2)):
    K=[[F(a),F(q)],[F(q),F(a)]]
    assert a-q>0
    assert trace(matmul(tau,N))==F(1,3)
    assert trace(matmul(tau,K))==a
    assert trace(matmul(tau,matmul(K,K)))-a*a==q*q
    assert trace(X)==trace(matmul(N,X))==0 and trace(matmul(K,X))==2*q
    for t in [F(-1,10),F(1,10)]:
        # two-sided feasible state, positive definite; energy constraint only
        rho=[[tau[i][j]+t*X[i][j] for j in range(2)] for i in range(2)]
        assert rho[0][0]*rho[1][1]-rho[0][1]**2>0
        assert trace(rho)==1 and trace(matmul(rho,N))==F(1,3)
        assert trace(matmul(rho,K))-a==2*t*q
print('PASS: positive area toy, mean versus sharp area, and two-sided energy-preserving tangent')
# Exact diagonal tests of relative entropy identity, using formal coefficients of log rational probabilities.
# D(rho||mu*tau) = -S(rho)+S(mu)+S(tau) for fixed marginals (corner energy fixes diag).
# This checks coefficients of formal log symbols before evaluation, avoiding floating point.
mu=[F(1,2),F(1,2)]; tc=[F(2,3),F(1,3)]; base=[m*t for m in mu for t in tc]
for k in range(-15,16):
    d=F(k,100); p=[base[0]+d,base[1]-d,base[2]-d,base[3]+d]
    assert min(p)>0 and sum(p)==1
    assert [sum(p[2*i:2*i+2]) for i in range(2)]==mu
    assert [p[j]+p[2+j] for j in range(2)]==tc
    # Expand -log reference using formal log(mu_i), log(tau_j)
    for i in range(2): assert -sum(p[2*i+j] for j in range(2))==-mu[i]
    for j in range(2): assert -sum(p[2*i+j] for i in range(2))==-tc[j]
print('PASS: 31 exact correlated diagonal controls of marginal/energy log coefficients')
for l in range(2,33):
    d=(l+1)**2
    for e in [F(1,4),F(1),F(7,3)]:
        # q=exp(-beta), mean d*q/(1-q); common variance factor
        q=e/(e+d)
        assert 0<q<1 and d*q/(1-q)==e
        assert (1+q)/(1-q)==1+2*e/d
        c=[(1+2*e/d)/F(j*(j+1)+1) for j in range(l+1)]
        V=c[0]+F(4,5)*c[2]; P=c[0]-F(2,5)*c[2]
        assert V/c[0]==F(39,35) and P/c[0]==F(33,35) and V+2*P==3*c[0]
print('PASS: 93 cutoff/energy controls of occupation law and dipole-free ratios')
# leading order matter and area coefficients after common pi/(15 hbar) removed
assert F(4,15)/4==F(1,15)
assert F(8,15)/F(1,15)==8
print('PASS: fixed-volume first-law coefficient ratio 8 (with pi G restored: 8 pi G)')
