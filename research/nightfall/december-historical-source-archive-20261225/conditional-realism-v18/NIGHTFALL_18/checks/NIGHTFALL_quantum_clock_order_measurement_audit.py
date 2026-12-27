"""Independent replay for the finite-dimensional pair-clock measurement certificate.

Exact determinant checks on rational-scaled probe observables; floating point
checks of decoder, stability, finite-duration bias and schedule bound.
"""
import itertools
import math
import numpy as np
import sympy as sp

rng = np.random.default_rng(20261226)
EPS = 2e-8


def exact_rank_test(d):
    """Independent rational matrix for the d²−1 tests; no irrational scaling."""
    I = sp.I
    A = sp.diag(*range(d))
    B = sp.zeros(d)
    for i in range(d - 1):
        B[i, d - 1] = B[d - 1, i] = 1
    pairs = list(itertools.combinations(range(d), 2))
    basis = []
    for i, j in pairs:
        E = sp.zeros(d); E[i,j] = E[j,i] = 1; basis.append(E)
        E = sp.zeros(d); E[i,j] = I; E[j,i] = -I; basis.append(E)
    for i in range(d-1):
        D = sp.zeros(d); D[i,i] = 1; D[d-1,d-1] = -1; basis.append(D)
    cols = []
    for F in basis:
        RA = I * (F*A - A*F)
        RB = I * (F*B - B*F)
        col = []
        for i,j in pairs:
            col.extend((sp.re(RA[i,j]), -sp.im(RA[i,j])))
        for i in range(d-1):
            j=d-1
            col.append((RB[i,i]+RB[j,j])/2-sp.im(RB[i,j]))
        cols.append(sp.Matrix(col))
    M = sp.Matrix.hstack(*cols)
    det = M.det()
    expected = d * math.prod((j-i)**2 for i,j in pairs)
    assert abs(det) == expected
    return abs(det)


def herm(d):
    z = rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    return (z+z.conj().T)/2


def osc(H):
    eig = np.linalg.eigvalsh(H)
    return eig[-1]-eig[0]


def norm(H):
    return np.linalg.norm(H,ord='fro')


def probes(d):
    A = np.diag(np.linspace(-1, 1, d))
    B = np.zeros((d,d))
    B[:-1,-1] = B[-1,:-1] = 1/np.sqrt(d-1)
    return A, B


def read_plus(R, i, j, imaginary=False):
    return ((R[i,i]+R[j,j]).real/2 +
            (-R[i,j].imag if imaginary else R[i,j].real))


def from_readout(RA,RB):
    d=len(RA)
    u=[];v=[];w=[]
    for i,j in itertools.combinations(range(d),2):
        u.append(read_plus(RA,i,j));v.append(read_plus(RA,i,j,True))
    for i in range(d-1):
        w.append(read_plus(RB,i,d-1,True))
    return np.array(u+v+w)


def data(F):
    A,B=probes(len(F))
    return from_readout(1j*(F@A-A@F),1j*(F@B-B@F))


def decode(y,d):
    A,B=probes(d); n=d*(d-1)//2
    u,v,w=y[:n],y[n:2*n],y[2*n:]
    E=np.zeros((d,d),complex)
    for k,(i,j) in enumerate(itertools.combinations(range(d),2)):
        E[i,j]=-(v[k]+1j*u[k])/(A[j,j]-A[i,i])
        E[j,i]=E[i,j].conjugate()
    R=1j*(E@B-B@E)
    r=np.array([read_plus(R,i,d-1,True) for i in range(d-1)])-w
    r*=np.sqrt(d-1)
    f=np.r_[r,0.]; f-=f.mean()
    return E+np.diag(f)


def exp_i(H,t):
    eig,V=np.linalg.eigh(H)
    return (V*np.exp(1j*t*eig))@V.conj().T


def finite_data(H,K,s,t):
    A,B=probes(len(H)); X=exp_i(H,s);Y=exp_i(K,t)
    XY=X@Y;YX=Y@X
    return from_readout(*[(XY@O@XY.conj().T-YX@O@YX.conj().T)/(s*t) for O in (A,B)])


def schedule_map(Hs, word, O):
    for i,t in reversed(word):
        U=exp_i(Hs[i],t); O=U@O@U.conj().T
    return O


print('exact scaled-probe determinants')
for d in range(2,9):
    print(f'd={d} |det|={exact_rank_test(d)}')

cases = [0,0,0,0,0,0]
max_e=0.; max_stab=0.; max_finite=0.; max_schedule=0.
for d in range(2,11):
    kd=np.sqrt(9*(d-1)**2+d-1); M=d*d-1
    for _ in range(40):
        F=herm(d);F-=F.trace()/d*np.eye(d)
        y=data(F)
        err=norm(decode(y,d)-F)
        max_e=max(max_e,err)
        assert err<EPS
        cases[0]+=1
        perturb=rng.normal(size=M)
        stab=norm(decode(y+perturb,d)-F)/(kd*np.linalg.norm(perturb))
        max_stab=max(max_stab,stab)
        assert stab<=1+EPS
        cases[1]+=1
        # Realize arbitrary trace-zero F via Fourier zero diagonal.
        eig,V=np.linalg.eigh(F)
        W=np.exp(2j*np.pi*np.outer(np.arange(d),np.arange(d))/d)/np.sqrt(d)
        U=V@W; Q=U.conj().T@F@U
        D=np.diag(np.arange(d));K=np.zeros((d,d),complex)
        for i,j in itertools.combinations(range(d),2):
            K[i,j]=-1j*Q[i,j]/(i-j); K[j,i]=K[i,j].conjugate()
        assert norm(1j*U@(D@K-K@D)@U.conj().T-F)<EPS
        cases[2]+=1
        H,K=herm(d),herm(d); F=1j*(H@K-K@H)
        # Choose finite steps small enough for positive a posteriori denominator.
        s=t=0.15/(np.sqrt(2*M)*kd*(osc(H)+osc(K)))
        alpha=s*osc(H)+t*osc(K)
        fd=finite_data(H,K,s,t)
        dd=data(F)
        bias=np.max(np.abs(fd-dd))
        allowance=alpha*osc(F)
        max_finite=max(max_finite,bias/allowance)
        assert bias<=allowance+EPS
        cases[3]+=1
        eps=rng.normal(size=M)*1e-4; measured=fd+eps
        Fhat=decode(measured,d)
        bound=(osc(Fhat)+np.sqrt(2)*kd*np.linalg.norm(eps))/(1-np.sqrt(2*M)*kd*alpha)
        assert osc(F)<=bound+EPS
        cases[4]+=1
        # Two words with equal total durations and different within-clock subdivisions.
        Hs=[herm(d) for _ in range(3)]
        totals=rng.uniform(0.001,0.005,size=3)
        w1=[];w2=[]
        for i,T in enumerate(totals):
            f1=rng.uniform(0,1,size=2);f1*=T/f1.sum()
            f2=rng.uniform(0,1,size=3);f2*=T/f2.sum()
            w1.extend((i,r) for r in f1);w2.extend((i,r) for r in f2)
        rng.shuffle(w1);rng.shuffle(w2)
        O=herm(d);O/=np.linalg.norm(O,2)
        diff=np.linalg.norm(schedule_map(Hs,w1,O)-schedule_map(Hs,w2,O),2)
        bd=sum(totals[i]*totals[j]*osc(1j*(Hs[i]@Hs[j]-Hs[j]@Hs[i])) for i,j in itertools.combinations(range(3),2))
        max_schedule=max(max_schedule,diff/bd)
        assert diff<=bd+EPS
        cases[5]+=1
    if d>=3:
        F=np.zeros((d,d),complex);F[0,1]=1j;F[1,0]=-1j
        assert abs(norm(F)/np.linalg.norm(data(F))-(d-1)/np.sqrt(2))<EPS
print('floating checks by group (decoder, stability, realizability, finite bias, a posteriori, schedule):',cases)
print('max reconstruction error',max_e)
print('max stability ratio',max_stab,'max finite bias ratio',max_finite,'max schedule ratio',max_schedule)
print('PASS')
