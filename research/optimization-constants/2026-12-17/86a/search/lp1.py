import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sys, json, time
from fractions import Fraction
import numpy as np
sys.path.insert(0,os.path.join(HERE,'..','upstream','sonny','src'))
import solver_core as sc, dense_ipm
cert=json.load(open(os.path.join(HERE,'..','upstream','sonny','cert_86a_ub.json')))
E=[Fraction(s) for s in cert['edges']]; R=[Fraction(s) for s in cert['node_densities']]
edges=np.array([float(x) for x in E]); polys=[list(map(int,q)) for q in cert['A']]
# constant-first? check
print('poly0',polys[0][:5], 'b0', cert['b'][0])
N=len(edges)-2; K=len(polys)
dens=np.array([float(r) for r in R]); m=float(sum((E[i+1]-E[i])*(R[i]+R[i+1])/2 for i in range(len(E)-1)))
w0=dens[1:-1]*(edges[2:]-edges[:-2])/2/m
b0=np.array([float(Fraction(x)) for x in cert['b']])/m
mx,mf=sc.find_local_minima_on_support(edges,w0,polys,b0,pts_per_cell=25,margin_thresh=1e-5)
print('sonny min f (float)',mf[:3], len(mx))
np.savez('seed.npz',w=w0,b=b0,mx=mx,mf=mf)
