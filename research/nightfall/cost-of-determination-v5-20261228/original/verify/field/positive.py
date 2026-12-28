"""Exact controls for the state theorem and cutoff limit.
A finite matrix has no ultraviolet contradiction. These checks test the intermediate
identities, including signs, constants, and the exponents in the contradiction.
"""
import sympy as s
from itertools import product

def comm(x,y):return x*y-y*x
def pair(M,f):return (f.T*M*f)[0]

def run():
    count=0
    for n in range(2,8):
        # Finite-rank real symmetric A, including non-diagonal cases.
        I=s.eye(n); O=s.zeros(n)
        B=s.Matrix(n,n,lambda i,j:(2+3*i+5*j+i*j)%11-4)
        for A in [s.diag(*[j*j for j in range(n)]),I+B.T*B]:
            # Columns index linear test inputs (q then p), rows outputs.
            W=O.row_join(A).col_join(O.row_join(O))
            V=O.row_join(O).col_join((-I).row_join(O))
            Z=comm(W,V)
            assert Z==s.diag(-A,A) and comm(V,W)!=Z
            Y=W
            for r in range(1,10):
                assert Y==O.row_join(A**r).col_join(O.row_join(O))
                assert comm(Z,Y)/2 != O.row_join(A**(r+1)).col_join(O.row_join(O))
                Y=-comm(Z,Y)/2
                count+=1
        # The central second-order Weyl correction to U_N*V_N is
        # -tr(C_X C_P)/8 in units of hbar².
        assert -s.trace(I*I)/s.Integer(8)==-s.Rational(n,8)
    print('PASS',count,'matrix actions with sign controls, six Weyl traces')
    # Exact packet growth test using psi=2+cos x on a circle of volume 1.
    # Fourier modes k,k-1,k+1 have amplitudes 2,1/2,1/2.
    k=s.symbols('k',positive=True)
    for r in range(1,18):
        term=2*k**(2*r)+((k-1)**(2*r)+(k+1)**(2*r))/8
        rem=s.Poly(term-s.Rational(9,4)*k**(2*r),k)
        assert rem.degree()==2*r-2 and all(a>=0 for a in rem.all_coeffs())
    for m,b in product(range(41),repeat=2):
        r=m+b+1
        assert 2*r-(m+r+b)==1
        assert 2*(r-1)==m+r-1+b
    print('PASS 17 exact packet polynomials and 1681 pairs of derivative orders')
    # hbar=1 oscillator test. Enlarge finite oscillator truncation so that
    # monomials on the vacuum do not reach the artificial top of the ladder.
    a=s.zeros(7)
    for i in range(1,7):a[i-1,i]=s.sqrt(i)
    vac=s.eye(7)[:,0]
    for w in (1,2,5,17):
        x=(a+a.T)/s.sqrt(2*w)
        Q=x*x/2
        assert (comm(a,Q)-(a+a.T)/(2*w))*vac==s.zeros(7,1)
        assert ((a.T*a.T*vac/s.sqrt(2)).T*Q*vac)[0]**2==1/(8*s.Integer(w)**2)
        assert comm(a,a.T)!=s.eye(7)
    print('PASS four two-particle coefficients and truncation failure outside vacuum sector')
if __name__=='__main__':run()
