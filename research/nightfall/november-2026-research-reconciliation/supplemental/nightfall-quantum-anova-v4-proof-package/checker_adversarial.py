"""Independent numerical adversary: construct actual source density matrices and POVMs.
Tests direct Born-rule Bayes gains, unrelated to exact closed-form oracle.
"""
import numpy as np
from functools import reduce

rng=np.random.default_rng(20261111)
X=np.array([[0.,1.],[1.,0.]])
I=np.eye(2)
def kron(items): return reduce(np.kron,items)
def gain_from_povm(states,prior,target,effects):
    # The exact optimized classical posterior estimator for a FIXED POVM
    probabilities=np.array([sum(w*np.real(np.trace(r@E)) for w,r in zip(prior,states)) for E in effects])
    signal=np.array([sum(w*x*np.real(np.trace(r@E)) for w,r,x in zip(prior,states,target)) for E in effects])
    assert min(probabilities)>0
    assert abs(sum(probabilities)-1)<1e-8
    return float(np.sum(signal**2/probabilities))

def local_basis_effects(theta):
    c,s=np.cos(theta),np.sin(theta)
    v=np.array([c,s]); u=np.array([-s,c]); return [np.outer(v,v),np.outer(u,u)]

def product_effects(thetas):
    effects=[np.array([[1.]])]
    for theta in thetas:
        effects=[np.kron(E,F) for E in effects for F in local_basis_effects(theta)]
    return effects

def source(n,p,a):
    b=np.diag([p,1-p]); plus=b+a*X; minus=b-a*X
    assert np.linalg.eigvalsh(minus).min()>=-1e-10
    states=[]; prior=[]; target=[]
    for k in range(1<<n):
        bits=[1 if (k>>i)&1 else -1 for i in range(n)]
        states.append(kron([plus if bit==1 else minus for bit in bits]))
        prior.append(2.**(-n)); target.append(np.prod(bits))
    return states,prior,target

def sld_gain(states,prior,target):
    B=sum(w*r for w,r in zip(prior,states))
    A=sum(w*x*r for w,r,x in zip(prior,states,target))
    val,U=np.linalg.eigh(B)
    Aw=U.T.conj()@A@U
    Lw=2*Aw/(val[:,None]+val[None,:])
    L=U@Lw@U.T.conj()
    # spectral PVM may contain eigenvalue degeneracy; all positive projectors
    eig,V=np.linalg.eigh(L)
    effects=[np.outer(V[:,j],V[:,j].conj()) for j in range(len(eig))]
    measurement_gain=gain_from_povm(states,prior,target,effects)
    expected=float(np.real(np.trace(A@L)))
    assert np.isclose(measurement_gain,expected,atol=1e-10)
    return expected

def run():
    print('BORN-RULE / ADVERSARIAL SEPARABLE-POVM AUDIT')
    for n in (2,3,4):
        p=.875; a=.25
        states,prior,target=source(n,p,a)
        global_gain=sld_gain(states,prior,target)
        local_cap=(4*a*a)**n
        # L_i=2*a*X, so measure each qubit in X basis
        sep_gain=gain_from_povm(states,prior,target,product_effects([np.pi/4]*n))
        assert np.isclose(sep_gain,local_cap,atol=1e-10)
        assert global_gain>sep_gain+1e-6
        worst=0.0
        for t in range(300):
            # convex mixing of independent product projective POVMs is a separable POVM
            povm=[]
            for j in range(4):
                angles=rng.uniform(-np.pi,np.pi,size=n)
                povm.extend([E/4 for E in product_effects(angles)])
            value=gain_from_povm(states,prior,target,povm)
            worst=max(worst,value)
            assert value<=local_cap+1e-9
        print(f'n={n}  joint={global_gain:.12f}  SEP-opt={local_cap:.12f}  random-SEP-max={worst:.12f} ratio={global_gain/local_cap:.8f}')
    print('PASS: 900 randomized separable POVMs, direct quantum source states, independent Lyapunov estimator')

if __name__=='__main__':run()
