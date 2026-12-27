"""Second, numerical implementation of the one-step calculation in the full
computational basis. Uses dense Pauli matrices instead of the 4 by 4 proof.
This is a transcription check. The exact results are in verify.py.
"""
import json,itertools
import numpy as np
from pathlib import Path
cert=json.loads(Path(__file__).with_name('cert.json').read_text())
x=np.array([[0,1],[1,0]])
y=np.array([[0,-1j],[1j,0]])
z=np.diag([1,-1]); base=[np.eye(2),x,y,z]
def product(factors):
    out=1
    for f in factors:out=np.kron(out,f)
    return out
def make(q,terms):
    out=np.zeros((512,512),complex)
    for mask,b,c,v in terms:
        bits=[base[(mask>>i)&1] for i in range(9)]
        bits[0]=base[b];bits[q]=base[c]
        out+=v*product(bits)
    return out
target=sum(product([base[int(perm[k//3]!=k%3)]for k in range(9)])for perm in itertools.permutations(range(3)))/6
def push_back(q,phase):
    r=np.array([[1+1j,1-1j],[1-1j,1+1j]])/2
    a=np.zeros((4,4),complex);a[:2,:2]=r;a[2,2]=phase
    b=np.zeros_like(a);b[0,3]=1
    order=[0,q]+[j for j in range(1,9) if j!=q]
    perm=np.arange(512).reshape([2]*9).transpose(order).reshape(-1)
    result=np.zeros_like(target,dtype=complex)
    for gate in (a,b):
        full=np.zeros_like(result)
        full[np.ix_(perm,perm)]=np.kron(gate,np.eye(128))
        result+=full.conj().T@target@full
    return result
for case in cert['upper']:
    q=case['second']
    est=make(q,case['terms'])/(18*case['scale'])
    emax=[]
    for phase in [1,(-3+4j)/5,np.exp(4j*np.pi/3)]:
        # diag(1,z) on the first (most significant) wire.
        D=np.repeat([1,phase],256)
        diff=push_back(q,phase)-D.conj()[:,None]*est*D[None,:]
        emax.append(abs(np.linalg.eigvalsh(diff)).max())
    if max(emax)>4/9+2e-12 or np.ptp(emax)>2e-12:raise ValueError('basis disagreement')
    print('full matrix PASS upper',q,case['extra'],'max error over three phases %.9f'%max(emax))
neg=cert['lower']
K=make(4,neg['terms'])
C=np.zeros_like(K)
for ww,cc in neg['envelope'].items():
    cho=int(ww)
    v=np.array([1])
    for j in range(9):
        if j in (0,4):continue
        v=np.kron(v,[1,-1 if cho>>j&1 else 1])
    outer=np.outer(v,v)/128
    ids=np.arange(512).reshape([2]*9).transpose([0,4,1,2,3,5,6,7,8]).ravel()
    mat=np.array([a+1j*b for a,b in cc]).reshape(4,4)
    C[np.ix_(ids,ids)]+=np.kron(mat,outer)
rhos=[(C+s*K)/C.trace() for s in (1,-1)]
for r in rhos:
    if abs(r.trace()-1)>2e-12 or np.linalg.eigvalsh(r).min()<-2e-12:raise ValueError('invalid state')
def marginal(A,drop):
    X=A.reshape([2]*18)
    for j in sorted(drop,reverse=True):
        X=np.trace(X,axis1=j,axis2=j+X.ndim//2)
    return X
for drop in [(0,1),(0,2),(3,4,5),(6,7),(6,8),(7,8)]:
    if np.max(abs(marginal(rhos[0]-rhos[1],drop)))>2e-12:raise ValueError('visible pair')
gap=np.trace((rhos[0]-rhos[1])@push_back(4,1)).real/2
if abs(gap-122444/267097)>2e-12:raise ValueError('gap')
print('full matrix PASS lower, physical states with matching marginals, half-gap %.9f'%gap)
