"""Heuristic seed generator. NumPy is used for discovery only.
The deliverable's exact verifier imports nothing from this file.
Usage: python generate.py > fresh.json ; python verify.py fresh.json
"""
import numpy as np
from itertools import combinations,permutations,product
from pathlib import Path
import json
def powers(A):
    for i in range(len(A)+1):
        yield from map(frozenset,combinations(A,i))
V=set(range(9))
rows=[set(range(i,i+3)) for i in (0,3,6)]
rects=[{i*3+j for i in a for j in b} for a in combinations(range(3),2)
       for b in combinations(range(3),2)]
targets=[V-{3*i+y[i] for i in range(3)} for y in permutations(range(3))]
code=[set()]+rects+targets
pauli=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])],complex)
def AB(t,pair):
    p,q=pair
    return np.kron(pauli[int(p in t)],pauli[int(q in t)])
def model(pair,extra):
    ms=[V-r for r in rows]
    if extra>=0:ms[1]=ms[1]|{extra}
    p,q=pair
    A=np.zeros((4,4),complex)
    A[:2,:2]=np.array([[1+1j,1-1j],[1-1j,1+1j]])/2
    A[2,2]=1
    B=np.zeros_like(A);B[0,3]=1
    rest=[a-set(pair) for a in code]
    signs=np.unique([[(-1)**len(r&v)for r in rest] for v in powers(V-set(pair))],axis=0)
    assert len(signs)==16
    H=np.zeros((16,4,4),complex)
    keys=[];m=[];keep=[]
    for i,a in enumerate(code):
        val=signs[:,i,None,None]
        P=AB(a,pair)
        if i>=10: H+=val*(A.conj().T@P@A+B.conj().T@P@B)
        for b,c in product(range(4),repeat=2):
            supp=rest[i]|({p}if b else set())|({q}if c else set())
            keys.append([sum(1<<k for k in rest[i]),b,c])
            m.append(val*np.kron(pauli[b],pauli[c]))
            keep.append(any(supp<=u for u in ms))
    return H,np.stack(m),np.array(keep),keys
def guess(pair,extra,limit,steps):
    H,M,keep,keys=model(pair,extra)
    g=M[keep].reshape(-1,256)
    def ker(X):
        return X-(np.real(g.conj()@X.ravel())@g).reshape(X.shape)/64
    h0=ker(H);y=h0.copy()
    for k in range(steps+1):
        r=h0+y-ker(y)
        if k==steps:break
        val,v=np.linalg.eigh(2*r-y)
        clip=(v*np.clip(val[:,None,:],-limit,limit))@v.conj().transpose(0,2,1)
        y+=clip-r
    def coeff(Y):
        return (M.reshape(256,256).conj()@Y.ravel()).real/64
    return M,coeff((H-r)*3),coeff(ker(r-y)),keys
def pack(keys,coeffs):
    return [a+[int(b)] for a,b in zip(keys,coeffs) if b!=0]
def upper(q,extra,den,steps):
    M,X,_,keys=guess((0,q),extra,2.51,steps)
    coeffs=np.rint(den*X)
    if extra==4:
        # Boundary case. Fixed rational seed with two saturated inequalities.
        coeffs[:]=0
        for m,a,b,v in json.loads(Path(__file__).with_name('tight.json').read_text()):
            coeffs[m*16+a*4+b]=v
    return dict(second=q,extra=extra,scale=den,terms=pack(keys,coeffs))
def lower():
    M,_,d,keys=guess((0,4),-1,2.5,42)
    D=np.rint(d*10000)
    terms=pack(keys,D)
    # Compute a rational positive envelope C for each of the 128 blocks.
    envelope={}
    for v in powers(V-{0,4}):
        w=sum(1<<j for j in v)
        mat=sum(h*(-1)**((m&w).bit_count())*np.kron(pauli[a],pauli[b])for m,a,b,h in terms)
        vals,vec=np.linalg.eigh(mat)
        c=(vec*np.abs(vals))@vec.conj().T
        C=np.rint(c.real)+1j*np.rint(c.imag)+4*np.eye(4)
        envelope[w]=[[int(e.real),int(e.imag)] for e in C.ravel()]
    return dict(terms=terms,envelope=envelope)
def choose(q,e):
    h,m,k,t=model((0,q),e)
    for n in range(0,41,6):
        _,c,_,_=guess((0,q),e,2.51,n)
        for den in [4,8,16,32,64,128,256,512]:
            err=3*h-np.einsum('i,ijkl->jkl',np.rint(c*den)/den,m)
            if np.abs(np.linalg.eigvalsh(err)).max()<=8.00000001:
                return upper(q,e,den,n)
    raise ValueError("no candidate")
cases=[choose(3,-1),choose(4,3),upper(4,4,8,0),choose(4,5)]
print(json.dumps(dict(upper=cases,lower=lower()),separators=(',',':')))
