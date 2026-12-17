import numpy as np, subprocess, cvxpy as cp, sys, json, os
G=int(sys.argv[1]); M=int(sys.argv[2]); MARG=float(sys.argv[3])
lam=1.00000073; CI=90
w=3/np.pi**2*np.pi/M
th=np.pi*(np.arange(M)+0.5)/M; c=np.cos(th); s=np.sin(th)
def H(pts):
    inp="\n".join("%.12f %.12f"%p for p in pts)
    out=subprocess.run(["./hdir",str(M)],input=inp,capture_output=True,text=True,check=True).stdout
    return np.array([np.array(l.split(),dtype=float) for l in out.strip().split("\n")])
def chord(p,sq):
    x0,x1,y0,y1=sq; px,py=p
    with np.errstate(divide='ignore',invalid='ignore'):
        tx0=(x0-px)/c; tx1=(x1-px)/c; ty0=(y0-py)/s; ty1=(y1-py)/s
    tmin=np.maximum(np.minimum(tx0,tx1),np.minimum(ty0,ty1))
    tmax=np.minimum(np.maximum(tx0,tx1),np.maximum(ty0,ty1))
    return np.maximum(0,tmax-tmin)
sq=lambda a,b:(CI+a/G,CI+(a+1)/G,CI+b/G,CI+(b+1)/G)
NS=int(os.environ.get('NS','2'))
verts=lambda a,b:[(CI+(a+i/NS)/G,CI+(b+j/NS)/G) for i in range(NS+1) for j in range(NS+1)]
# vertex base norms
allv=sorted(set(v for a in range(G) for b in range(G) for v in verts(a,b)))
Hv=H(allv); kv=dict(zip(allv,w*(Hv**2).sum(1)*lam**2)); Hd=dict(zip(allv,Hv))
cand=[(a,b) for a in range(G) for b in range(G) if max(kv[v] for v in verts(a,b))<1-MARG-1e-6]
order=sorted(cand,key=lambda ab:-max(kv[v] for v in verts(*ab)))
print("cand",len(cand),"min vertex K",min(kv.values()))
K=len(order); e=cp.Variable(K,nonneg=True); cons=[]
for k,(a,b) in enumerate(order):
    for p in verts(a,b):
        B=np.stack([lam*Hd[p]]+[chord(p,sq(*order[j]))/96 for j in range(k+1)],1)*np.sqrt(w)
        Gm=B.T@B
        ev,V=np.linalg.eigh(Gm); ev=np.clip(ev,0,None)
        R=(V*np.sqrt(ev)).T
        cons.append(cp.norm(R@cp.hstack([np.ones(1),e[:k+1]]),2)<=np.sqrt(1-MARG))
area=1/(96*G)**2
prob=cp.Problem(cp.Maximize(cp.sum(e)*area),cons)
prob.solve(solver="CLARABEL")
print(prob.status,"gain over base",prob.value,"vs Prellberg",0.9393487/196608)
json.dump({"G":G,"M":M,"MARG":MARG,"order":order,"e":list(map(float,e.value))},open("sol2_G%d_ns%d.json"%(G,NS),"w"))
