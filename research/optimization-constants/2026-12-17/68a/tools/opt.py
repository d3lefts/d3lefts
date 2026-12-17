import sys, json, numpy as np, mpmath as mp
from scipy.optimize import linprog
from model import load, geometry
mp.mp.dps=50
cert=sys.argv[1]; c=mp.mpf(sys.argv[2]); out=sys.argv[3]
c0,Rs,ts,ws,ss,vs=load(cert); R=mp.mpf(Rs)
q,kap,betas,gR=geometry(c,R,ts)
tsx=[q]+[mp.mpf(x) for x in ts[1:]]
t=np.array([float(x) for x in tsx]); b=np.array([float(x) for x in betas]); lt=np.log(t)
Rf=float(R); gRf=float(gR); lq=float(mp.log(q))
ls=np.array([float(mp.log(mp.mpf(s))) for s in ss]); one_s=np.array([float(1+mp.mpf(s)) for s in ss])
nI=len(t); nJ=len(ss); KC=1462
def rows(ks):
    ks=np.asarray(ks,float)
    tau=np.exp((ks+1)*np.log(Rf))/(ks+1)
    J=gRf*(1-np.exp((ks+1)*np.log(Rf))*(1+(ks+1)*(1-Rf)))/((ks+1)*(ks+2))
    E=np.exp(np.outer(ks,lt))/tau[:,None]
    H=one_s[None,:]/(1+np.exp(np.minimum(ls[None,:]-ks[:,None]*lq,700)))/tau[:,None]
    H[ks>=KC,:]=0.0   # verifier uses nu>=0 lower bound beyond k_cut (A), tiny upper bound for B
    return E,H,J/tau
wRmin=float(mp.mpf(ws[-1]))
W0=np.array([float(mp.mpf(x)) for x in ws]); V0=np.array([float(mp.mpf(x)) for x in vs]); EPS=float(sys.argv[4]) if len(sys.argv)>4 else 1e-6
def solve(ks):
    E,H,Jt=rows(ks); K=len(ks)
    a0=E@W0+H@V0-1; b0=Jt+1-E@(W0*b)-H@V0
    # vars y (dw=EPS*y*W0 relative), z (dv=EPS*z*V0), d (delta/EPS)
    Ew=E*W0[None,:]; Hv=H*V0[None,:]
    A1=np.hstack([-Ew,-Hv,np.ones((K,1))]); r1=a0/EPS
    A2=np.hstack([Ew*b[None,:],Hv,np.ones((K,1))]); r2=b0/EPS
    lo=-1/EPS
    bounds=[(lo,1/EPS)]*(nI+nJ)+[(None,None)]
    bounds[nI-1]=(0,1/EPS)
    cost=np.zeros(nI+nJ+1); cost[-1]=-1
    r=linprog(cost,A_ub=np.vstack([A1,A2]),b_ub=np.concatenate([r1,r2]),bounds=bounds,method='highs')
    if r.status!=0: print(r.message); sys.exit(1)
    x=r.x
    return W0*(1+EPS*x[:nI]), V0*(1+EPS*x[nI:nI+nJ]), EPS*x[-1]
def solve_old(ks):
    E,H,Jt=rows(ks); K=len(ks)
    M=np.hstack([E,H]); sc=M.max(axis=0); sc[sc<=0]=1
    Es=E/sc[:nI]; Hs=H/sc[nI:]
    A1=np.hstack([-Es,-Hs,np.ones((K,1))]); A2=np.hstack([Es*b[None,:],Hs,np.ones((K,1))])
    bounds=[(0,None)]*(nI+nJ)+[(None,1e-3)]; bounds[nI-1]=(wRmin*sc[nI-1],None)
    cost=np.zeros(nI+nJ+1); cost[-1]=-1
    r=linprog(cost,A_ub=np.vstack([A1,A2]),b_ub=np.concatenate([-np.ones(K),Jt+1]),bounds=bounds,method='highs')
    x=r.x/np.concatenate([sc,[1]]); return x[:nI],x[nI:nI+nJ],x[-1]
def fullcheck(w,v,kmax):
    worst=[]; mins=[]
    for k0 in range(0,kmax+1,200000):
        ks=np.arange(k0,min(kmax+1,k0+200000)).astype(float)
        E,H,Jt=rows(ks) if k0<KC else (None,None,None)
        if k0>=KC:
            tau=np.exp((ks+1)*np.log(Rf))/(ks+1)
            J=gRf*(1-np.exp((ks+1)*np.log(Rf))*(1+(ks+1)*(1-Rf)))/((ks+1)*(ks+2))
            Ew=np.exp(np.outer(ks,lt))
            a=(Ew@w)/tau-1; bb=J/tau+1-(Ew@(w*b))/tau
        else:
            a=E@w+H@v-1; bb=Jt+1-E@(w*b)-H@v
        m=np.minimum(a,bb); mins.append((m.min(),ks[np.argmin(m)]))
        # local minima
        idx=np.where((m[1:-1]<=m[:-2])&(m[1:-1]<=m[2:]))[0]+1
        worst+=list(zip(m[idx],ks[idx]))
    worst.sort(); return min(mins), worst
ks=np.unique(np.concatenate([np.arange(0,2000),np.round(np.geomspace(2000,2.6e6,3000))]))
kA=None
for it in range(8):
    w,v,d=solve(ks)
    w=np.maximum(w,0); v=np.maximum(v,0)
    kA=int(Rf/w[-1])+1
    (mn,kmn),worst=fullcheck(w,v,kA)
    print(it,"lp delta",d,"full min",mn,"at",kmn,"kA",kA,"nzv",(v>0).sum(),"nzw",(w>0).sum(),flush=True)
    add=[k for m,k in worst[:300] if m<0.7*d]
    if mn>0.7*d: break
    ks=np.unique(np.concatenate([ks,add]))
json.dump({"c":sys.argv[2],"w":[repr(float(x)) for x in w],"v":[repr(float(x)) for x in v],"delta":d,"fullmin":mn},open(out,"w"))
