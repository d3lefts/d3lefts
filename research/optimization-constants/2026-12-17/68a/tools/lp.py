import sys, json, numpy as np, mpmath as mp
from scipy.optimize import linprog
from model import geometry, load
mp.mp.dps=40
def build(c, R, ts, ss, ks):
    q,kap,betas,gR=geometry(c,R,ts)
    qf=float(q); Rf=float(R); gR=float(gR)
    ts=[q]+[mp.mpf(t) for t in ts[1:]]
    t=np.array([float(x) for x in ts]); b=np.array([float(x) for x in betas])
    ks=np.asarray(ks,dtype=np.float64)
    lt=np.log(t)
    tau=np.exp((ks+1)*np.log(Rf))/(ks+1)
    J=gR*(1-np.exp((ks+1)*np.log(Rf))*(1+(ks+1)*(1-Rf)))/((ks+1)*(ks+2))
    E=np.exp(np.outer(ks,lt) - np.log(tau)[:,None])            # t^k/tau
    ls=np.array([float(mp.log(mp.mpf(s))) for s in ss]); one_s=np.array([float(1+mp.mpf(s)) for s in ss])
    Z=ls[None,:]-ks[:,None]*np.log(qf)
    H=one_s[None,:]/(1+np.exp(np.minimum(Z,700)))/tau[:,None]   # h_s(k)/tau
    return t,b,E,H,J/tau,tau,gR,qf
def solve(c,R,ts,ss,ks,wRmin):
    t,b,E,H,Jt,tau,gR,q=build(c,R,ts,ss,ks)
    nI=len(t); nJ=H.shape[1]; K=len(ks)
    # vars: w(nI), v(nJ), delta ; maximize delta
    # A: E w + H v - 1 >= d   ->  -E w - H v + d <= -1
    # B: Jt + 1 - E(b w) - H v >= d  ->  E b w + H v + d <= Jt+1
    A1=np.hstack([-E,-H,np.ones((K,1))]); b1=-np.ones(K)
    A2=np.hstack([E*b[None,:],H,np.ones((K,1))]); b2=Jt+1
    Aub=np.vstack([A1,A2]); bub=np.concatenate([b1,b2])
    bounds=[(0,None)]*(nI+nJ)+[(None,1e-3)]
    bounds[nI-1]=(wRmin,None)
    cost=np.zeros(nI+nJ+1); cost[-1]=-1
    r=linprog(cost,A_ub=Aub,b_ub=bub,bounds=bounds,method='highs',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    return r
if __name__=="__main__":
    c0,R,ts,ws,ss,vs=load(sys.argv[1])
    ks=np.unique(np.concatenate([np.arange(0,2000),np.round(np.geomspace(2000,2.6e6,3000))]))
    for c in sys.argv[2:]:
        r=solve(mp.mpf(c),mp.mpf(R),ts,ss,ks,4.0e-7)
        print(c, r.status, r.message[:40], -r.fun if r.status==0 else None, flush=True)
