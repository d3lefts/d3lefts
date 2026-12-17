import json, sys, numpy as np, mpmath as mp
mp.mp.dps=40
def Phi(x,q,N=200):
    p=mp.mpf(1)
    for n in range(N):
        p*= (1-x*q**n)/(1+x*q**n)
    return p
def geometry(c,R,ts):
    c=mp.mpf(c); R=mp.mpf(R); q=c*c
    kap=Phi(c,q)**2
    betas=[]
    for t in ts:
        t=mp.mpf(t)
        if abs(t-q)<mp.mpf(10)**-30: betas.append(mp.mpf(1)); continue
        sig=kap*(1-t)/(1+t)*Phi(q*t,q)*Phi(q/t,q)
        betas.append((1-sig)/(1+sig))
    kR=kap/2*Phi(q*R,q)*Phi(q/R,q)
    gR=2*kR/(1+kR*(1-R))
    return q,kap,betas,gR
def load(path):
    d=json.load(open(path))
    ts=[a['t'] for a in d['radial_atoms']]; ws=[a['weight'] for a in d['radial_atoms']]
    ss=[a['s'] for a in d['kernel_atoms']]; vs=[a['weight'] for a in d['kernel_atoms']]
    return d['c'],d['R'],ts,ws,ss,vs
def AB(ks,c,R,ts,ws,ss,vs):
    q,kap,betas,gR=geometry(c,R,ts)
    q=float(q); R=float(R); gR=float(gR)
    ks=np.asarray(ks,dtype=np.float64)
    t=np.array([float(x) for x in ts]); w=np.array([float(x) for x in ws]); b=np.array([float(x) for x in betas])
    # kernel: h_s(k)=(1+s) q^k/(q^k+s) = (1+s)/(1+ s/q^k) ; use logs
    ls=np.array([float(mp.log(mp.mpf(s))) for s in ss]); v=np.array([float(mp.mpf(x)*(1+mp.mpf(s))) for x,s in zip(vs,ss)])
    lq=np.log(q)
    E=np.exp(np.outer(ks,np.log(t)))          # (K, I)
    nu=np.zeros(len(ks))
    for j in range(len(ls)):
        z=ls[j]-ks*lq   # log(s/q^k)
        nu+= v[j]/(1+np.exp(np.minimum(z,700)))
    tau=np.exp((ks+1)*np.log(R))/(ks+1)
    J=gR*(1-np.exp((ks+1)*np.log(R))*(1+(ks+1)*(1-R)))/((ks+1)*(ks+2))
    A=E@w+nu-tau
    B=J+tau-E@(w*b)-nu
    return A,B,tau,J
if __name__=="__main__":
    c,R,ts,ws,ss,vs=load(sys.argv[1])
    ks=np.unique(np.concatenate([np.arange(0,3000),np.round(np.geomspace(3000,2.6e6,20000))]))
    A,B,tau,J=AB(ks,c,R,ts,ws,ss,vs)
    ra=A/tau; rb=B/(J+tau)
    i=np.argmin(ra); j=np.argmin(rb)
    print("minA/tau",ra[i],ks[i]," minB/(J+tau)",rb[j],ks[j])
    rb2=B/tau; j2=np.argmin(rb2); print("minB/tau",rb2[j2],ks[j2])
