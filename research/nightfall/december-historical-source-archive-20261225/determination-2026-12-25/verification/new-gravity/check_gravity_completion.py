#!/usr/bin/env python3
"""Independent checks of the exact visibility and relational covariance classifications."""
import itertools
import numpy as np
from scipy.linalg import null_space
rng=np.random.default_rng(15122026)
low=lambda M:np.linalg.eigvalsh((M+M.conj().T)/2)[0]
def pt(M): return M.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
def matrix(a,b,t1,t2,x,y):
 A=b*np.exp(1j*t2/2); B=a*np.exp(1j*t1/2)
 return np.array([[1,A,B,x],[A.conjugate(),1,y,B.conjugate()],[B.conjugate(),y,1,A.conjugate()],[x,B,A,1]],complex)
def pq(a,b,t1,t2):
 A=b*np.exp(1j*t2/2); B=a*np.exp(1j*t1/2)
 return max(abs(A+B),abs(A.conjugate()+B)),max(abs(A-B),abs(A.conjugate()-B))
def exact_gap(a,b,t1,t2): return 2-sum(pq(a,b,t1,t2))
def old_gap(a,b,t1,t2): return 2-(a+b)*np.cos((t1-t2)/4)-abs(a*np.exp(1j*t1/2)-b*np.exp(-1j*t2/2))
# The simultaneous bit-flip twirl preserves all specified edges and PPT.
J=np.fliplr(np.eye(4))
for i in range(1000):
 a,b=rng.random(2);t1,t2=rng.uniform(-2*np.pi,2*np.pi,2);x,y=rng.uniform(-1,1,2)
 M=matrix(a,b,t1,t2,x,y)
 assert np.max(abs(J@M@J-M))<1e-13
 # Independent eigenvalue comparison of both parity blocks and the full matrix.
 U=np.array([[1,0,1,0],[0,1,0,1],[0,1,0,-1],[1,0,-1,0]],float)/np.sqrt(2)
 for N in [M,pt(M)]:
  R=U.T@N@U
  assert np.max(abs(R[:2,2:]))<1e-13
  assert np.max(abs(np.sort(np.r_[np.linalg.eigvalsh(R[:2,:2]),np.linalg.eigvalsh(R[2:,2:])])-np.linalg.eigvalsh(N)))<1e-12
print("PASS 1000 phase pairs: parity decomposition and both partial-transpose blocks.")
yes=no=0
for i in range(6000):
 a,b=rng.random(2);t1,t2=rng.uniform(-2*np.pi,2*np.pi,2)
 P,Q=pq(a,b,t1,t2);k=(P-Q)/2
 # For both matrices feasibility at this explicit k iff P+Q<=2.
 M=matrix(a,b,t1,t2,k,k)
 assert (min(low(M),low(pt(M)))>=-1e-10)==(P+Q<=2+1e-10)
 yes+=P+Q<=2;no+=P+Q>2
print("PASS 6000 analytic completions:",yes,"feasible and",no,"infeasible.")
# Find a small, readable separating witness for the earlier inequality.
best=None
for a,b,t1,t2 in itertools.product([.2,.3,.4,.5,.6,.7,.8,.9],repeat=4):
 if a==b or t1==t2:continue
 t1*=np.pi;t2*=np.pi
 previous=old_gap(a,b,t1,t2); gap=exact_gap(a,b,t1,t2)
 if previous>.002 and gap<-.002 and (best is None or min(previous,-gap)>best[0]):best=(min(previous,-gap),a,b,t1/np.pi,t2/np.pi,previous,gap)
assert best
print("PASS old inequality admits an impossible datum, a,b,theta1/pi,theta2/pi,old slack,new slack:",best[1:])
for _ in range(1000):
 a,b=rng.random(2);t=rng.uniform(0,np.pi)
 assert (exact_gap(a,b,t,t)>=-1e-11)==((1-a)*(1-b)>=a*b*np.sin(t/2)**2-1e-11)
print("PASS 1000 equal-response exact product identities.")
# Independent semidefinite optimization, if solver is available.
try:
 import cvxpy as cp
 def sdp(a,t1,t2):
  M=cp.Variable((4,4),hermitian=True);b=cp.Variable()
  PT=cp.bmat([[M[2*i+l,2*k+j] for k in (0,1) for l in (0,1)] for i in (0,1) for j in (0,1)])
  cons=[M>>0,PT>>0,cp.diag(M)==1,b>=0,M[0,2]==a*np.exp(1j*t1/2),M[1,3]==a*np.exp(-1j*t1/2),M[0,1]==b*np.exp(1j*t2/2),M[2,3]==b*np.exp(-1j*t2/2)]
  return cp.Problem(cp.Maximize(b),cons).solve(solver="CLARABEL")
 from scipy.optimize import brentq
 errs=[]
 for _ in range(64):
  a=rng.uniform(.05,.97);t1,t2=rng.uniform(0,np.pi,2)
  exact=1. if exact_gap(a,1,t1,t2)>=0 else brentq(lambda b:exact_gap(a,b,t1,t2),0,1)
  value=sdp(a,t1,t2);errs.append(abs(value-exact))
 assert max(errs)<1e-5
 print("PASS 64 independent complex SDPs; maximum boundary error",max(errs))
except ImportError:
 print("SKIP SDP comparison: cvxpy not installed.")
# For relativistic clock comparisons, classify the projected all-cut cone.
def cuts(n):return [S for k in range(1,n) for S in itertools.combinations(range(n),k) if 0 in S]
def anti(beta,S):
 d=np.array([int(i in S) for i in range(len(beta))]);return beta*(d[:,None]-d[None,:])
def lift(C,L,As,eps):
 # The last basis vector is the common-time direction.
 n=L.shape[1];T=np.vstack([L,np.ones(n)/np.sqrt(n)]);inv=np.linalg.inv(T)
 Q=C+eps*np.eye(n-1);limit=0.
 for A in As:
  B=T@A@T.T;K=Q+1j*B[:-1,:-1];a=1j*B[:-1,-1]
  assert low(K)>0
  limit=max(limit,(a.conj()@np.linalg.solve(K,a)).real)
 V=inv@np.block([[Q,np.zeros((n-1,1))],[np.zeros((1,n-1)),np.array([[limit+1.]])]])@inv.T
 assert np.max(abs(L@V@L.T-Q))<max(1e-8,limit*1e-12)
 assert min(low(V+1j*A) for A in As)>-max(1e-8,limit*1e-12)
 return V,limit
for n in [2,3,4,5]:
 for _ in range(45):
  coords=rng.normal(size=(n,3));D=np.linalg.norm(coords[:,None]-coords[None,:],axis=-1);beta=np.divide(1,D,where=D>0,out=np.zeros_like(D))
  L=null_space(np.ones((1,n))).T
  As=[anti(beta,S) for S in cuts(n)]
  scale=max(-low(1j*L@A@L.T) for A in As)
  lift(scale*np.eye(n-1),L,As,.001)
print("PASS 180 random two-to-five-clock geometries: positive finite lifts of projected boundary.")
L=np.array([[1.,-1.,0],[0,1.,-1.]])
for _ in range(150):
 coords=rng.normal(size=(3,3));D=np.linalg.norm(coords[:,None]-coords[None,:],axis=-1);beta=np.divide(1,D,where=D>0,out=np.zeros_like(D))
 As=[anti(beta,S) for S in cuts(3)];spread=max(beta[0,1],beta[0,2],beta[1,2])-min(beta[0,1],beta[0,2],beta[1,2])
 # exact projected determinant cone; saturate with specified correlation
 v1=max(.01,spread)*rng.uniform(.3,3);cov=rng.uniform(-2,2)*spread;v2=(spread**2+cov**2)/v1
 C=np.array([[v1,cov],[cov,v2]])
 assert abs(np.linalg.det(C)-spread**2)<1e-10*max(1,spread**2)
 assert min(low(C+1j*L@A@L.T) for A in As)>-1e-10
 V,_=lift(C,L,As,max(.001,spread*.001))
 assert min(low(.9*C+1j*L@A@L.T) for A in As)<0
print("PASS 150 three-clock determinant boundaries; under-bound false variants rejected.")
print("All checks passed.")
# Independently advancing clocks: noise confined to the advancing clock can
# pass the diagonal ray while failing almost every other ray at threshold.
beta=1.0; A=np.array([[0,beta],[-beta,0]],float)
for _ in range(1000):
 s,t=rng.uniform(0,3,2);v1,v2=rng.uniform(.01,4,2)
 M=np.diag([s*v1,t*v2])+1j*(s+t)*A/2
 predicted=s*t*v1*v2>=beta**2*(s+t)**2/4
 assert (low(M)>=-1e-12)==predicted
for s,t in [(1.,1.),(1.,2.),(0.,1.),(2.,0.)]:
 M=np.diag([s,t])+1j*(s+t)*A/2
 assert (low(M)>=-1e-12)==(s==t)
# A common full covariance can legally be split across both generators.
for _ in range(100):
 s,t=rng.uniform(0,3,2)
 V=np.diag([2.,.5])
 assert low((s+t)*(V+1j*A)/2)>=-1e-12
print("PASS 1000 directional determinant cases and 100 distributed-noise lifts; one-sided threshold fails unequal advances.")
