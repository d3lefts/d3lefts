import itertools as it
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from fractions import Fraction
pairs=list(it.combinations(range(5),2))
cells=[(i,j,a,b) for i,j in pairs for a,b in it.product(range(3),repeat=2)]
world=list(it.product(range(3),repeat=5))
n=110 # 90 signed coefficients + 10 purchased and 10 unused class counts
rows=[];lo=[];hi=[]
def add(terms,l,u): rows.append(terms);lo.append(l);hi.append(u)
for y in world:
    if y[:2]!=(0,0) or y==(0,)*5:
        add({cid:1 for cid,(i,j,a,b) in enumerate(cells) if (y[i],y[j])==(a,b)},0,np.inf)
add({c:1 for c in range(90)},-np.inf,-1)
for c in range(90):
    p=c//9
    add({c:1,90+p:1},0,np.inf)
    add({c:1,100+p:-1},-np.inf,0)
A=np.zeros((len(rows),n))
for k,row in enumerate(rows):
    for j,v in row.items(): A[k,j]=v
base=LinearConstraint(A,lo,hi)
bounds=Bounds(np.r_[np.full(90,-np.inf),np.zeros(20)],np.full(n,np.inf))
for mode, idx in [('minus',90),('plus',100)]:
    c=np.zeros(n);c[idx:idx+10]=1
    res=milp(c,integrality=np.ones(n),bounds=bounds,constraints=base,options={'time_limit':25})
    print(mode,res.message,res.fun,flush=True)
    if res.x is None:continue
    v=np.round(res.x).astype(int)
    assert np.max(np.abs(res.x-v))<1e-5
    d=v[:90]
    neg=[max(0,-min(d[9*p:9*p+9])) for p in range(10)]
    pos=[max(0,max(d[9*p:9*p+9])) for p in range(10)]
    assert d.sum()<0
    assert all(sum(d[c] for c,(i,j,a,b) in enumerate(cells) if (y[i],y[j])==(a,b))>=0 for y in world if y[:2]!=(0,0) or y==(0,)*5)
    print('classes',sum(neg),sum(pos),'labels',sum(-x for x in d if x<0),sum(x for x in d if x>0),flush=True)
    print('coeffs',[(tuple(cell),int(x)) for cell,x in zip(cells,d) if x],flush=True)
