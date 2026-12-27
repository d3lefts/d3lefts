import itertools as it
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
pairs=list(it.combinations(range(5),2))
cells=[(i,j,a,b) for i,j in pairs for a,b in it.product(range(2),repeat=2)]
world=list(it.product(range(2),repeat=5))
n=100 # d 40; negative classes 10; positive classes 10; abs40
rows=[];lo=[];hi=[]
def add(terms,l,u):rows.append(terms);lo.append(l);hi.append(u)
# binary z_i=1 signifies zero trit. The selected unique word is all ones.
for y in world:
 if y[:2]!=(1,1) or y==(1,)*5:
  add({cid:1 for cid,(i,j,a,b) in enumerate(cells) if (y[i],y[j])==(a,b)},0,np.inf)
mult=[(1 if a else 2)*(1 if b else 2) for i,j,a,b in cells]
add({i:m for i,m in enumerate(mult)},-np.inf,-1)
for c in range(40):
 p=c//4
 add({c:1,40+p:1},0,np.inf);add({c:1,50+p:-1},-np.inf,0)
 add({c:1,60+c:1},0,np.inf);add({c:1,60+c:-1},-np.inf,0)
A=np.zeros((len(rows),n))
for k,row in enumerate(rows):
 for j,v in row.items(): A[k,j]=v
base=LinearConstraint(A,lo,hi)
bounds=Bounds(np.r_[np.full(40,-np.inf),np.zeros(60)],np.full(n,np.inf))
for mode,idx,cap in [('minus',40,5),('plus',50,3)]:
 c=np.zeros(n); c[60:]=mult; c[40:60]=.001
 extra=np.zeros(n);extra[idx:idx+10]=1
 res=milp(c,integrality=np.ones(n),bounds=bounds,constraints=[base,LinearConstraint(extra,-np.inf,cap)],options={'time_limit':25})
 print(mode,res.message,res.fun,flush=True)
 if res.x is None:continue
 v=np.round(res.x).astype(int);d=v[:40]
 neg=[max(0,-min(d[4*p:4*p+4])) for p in range(10)];pos=[max(0,max(d[4*p:4*p+4])) for p in range(10)]
 assert np.dot(d,mult)<0
 assert all(sum(d[c] for c,(i,j,a,b) in enumerate(cells) if (y[i],y[j])==(a,b))>=0 for y in world if y[:2]!=(1,1) or y==(1,)*5)
 print('classes',sum(neg),sum(pos),'labels',sum(-x*m for x,m in zip(d,mult) if x<0),sum(x*m for x,m in zip(d,mult) if x>0),flush=True)
 print('coeffs',[(tuple(cell),int(x)) for cell,x in zip(cells,d) if x],flush=True)
