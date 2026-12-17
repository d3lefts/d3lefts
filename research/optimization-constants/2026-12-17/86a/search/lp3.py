import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sys, json, time
from fractions import Fraction
import numpy as np
sys.path.insert(0,os.path.join(HERE,'..','upstream','sonny','src'))
import solver_core as sc, dense_ipm
sys.path.insert(0,HERE); import rootpatch
eps_f=float(sys.argv[1]); eps_int=float(sys.argv[2]); tag=sys.argv[3]
cert=json.load(open(os.path.join(HERE,'..','upstream','sonny','cert_86a_ub.json')))
edges=np.array([float(Fraction(x)) for x in cert['edges']]); polys=[list(map(int,q)) for q in cert['A']]
N=len(edges)-2; K=len(polys)
x_cons=np.sort((lambda d: d['x_cons'] if 'x_cons' in d.files else d['mx'])(np.load(sys.argv[4])))
ppc=int(sys.argv[5])
L_mat=np.array([sc.eval_poly_log_integrals(q,edges) for q in polys])
c=np.zeros(N+K); c[:N]=(edges[:-2]+edges[1:-1]+edges[2:])/3; e=np.zeros(N+K); e[:N]=1
def dedup(a,g=1e-8):
    a=np.sort(a); k=[0]
    for i in range(1,len(a)):
        if a[i]-a[k[-1]]>=g: k.append(i)
    return a[k]
for rd in range(10):
    M=len(x_cons)
    U=sc.eval_hat_U_real(x_cons,edges); Q=np.column_stack([sc.eval_log_abs_poly(x_cons,q) for q in polys])
    A=np.zeros((M+K+1,N+K)); h=np.zeros(M+K+1)
    A[:M,:N]=U; A[:M,N:]=-Q; h[:M]=eps_f; A[M:M+K,:N]=L_mat; h[M:M+K]=eps_int
    A[M+K,N:]=[-(len(q)-1) for q in polys]; h[M+K]=-(1-1e-3)
    res=dense_ipm.solve_dense_lp(c,A,h,e,max_iter=110,tol=1e-10)
    w=np.maximum(res['x'][:N],0); b=np.maximum(res['x'][N:],0)
    mx,mf=sc.find_local_minima_on_support(edges,w,polys,b,pts_per_cell=ppc,margin_thresh=1e-3)
    mn=float(mf.min()) if len(mf) else 1
    print(f'rd{rd} M={M} obj={res["obj"]:.13f} gap={res["gap"]:.1e} t={res["elapsed"]:.0f}s minf={mn:.3e} nlow={(mf<0.5*eps_f).sum()}',flush=True)
    np.savez(f'sol_{tag}.npz',w=w,b=b,x_cons=x_cons,obj=res['obj'],minf=mn,y=res['y'])
    if mn>=0.5*eps_f: break
    x_cons=dedup(np.concatenate([x_cons,mx[mf<0.9*eps_f]]))
