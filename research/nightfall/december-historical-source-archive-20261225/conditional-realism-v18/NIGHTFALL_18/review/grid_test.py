import numpy as np
import itertools
def sum_modes(N,R,kind):
    g=range(-2*R-2,2*R+3)
    t=np.array([x for x in itertools.product(g,repeat=3) if sum(x)%2==0 and (kind=='Si' or x[2]%2)])
    r=.5*t+(.25 if kind=='Si' else 0.0)
    mask=np.linalg.norm(r,axis=1)<=R
    t=t[mask];r=r[mask];d=np.linalg.norm(r,axis=1)
    H=3*r[:,:,None]*r[:,None,:]/d[:,None,None]**5-np.eye(3)/d[:,None,None]**3
    # use full cubic Fourier torus after discarding a common shift phase
    out=np.empty([N,N,N,3,3],dtype=complex)
    for i in range(3):
        for j in range(i,3):
            f=np.zeros((N,N,N))
            np.add.at(f,tuple(t.T%N),H[:,i,j])
            out[...,i,j]=out[...,j,i]=np.fft.fftn(f)
    J=0
    for s in out: J+=np.linalg.svd(s,compute_uv=False).sum()
    a=5.431e-10 if kind=='Si' else 3.61e-10
    P=J/N**3*1.054571817e-34*6.6743e-11/(2*a**3)
    print(kind,'N',N,'R',R,'sites',len(d),'P',P,'pairs',.6*P*2329*.5e-3/(373e-6*1.602176634e-19)*1e-6 if kind=='Si' else '-')
if __name__=='__main__':
    for k in ('Cu','Si'):
        for N,R in [(32,3),(48,5),(64,8),(96,12)]:sum_modes(N,R,k)
