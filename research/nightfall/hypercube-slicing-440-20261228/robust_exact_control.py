from robust_exact import formula
from pysat.solvers import Solver
raw=open('soiffer_results.txt').read().splitlines();i=raw.index('7 5 440');A=[list(map(int,row.split()[:-1])) for row in raw[i+1:i+6]]
rows=[sum((a<0)<<j for j,a in enumerate(row)) for row in A];c=tuple(sum(((s>>k)&1)<<h for h,s in enumerate(rows)) for k in range(7))
cl,nv,E,_=formula(c,7,8);N=128
vals=[[2*sum(a*(1 if x>>j&1 else -1) for j,a in enumerate(row))-1 for x in range(N)] for row in A]
assert all(v!=0 for row in vals for v in row)
miss=[(x,k) for x,k in E if not any(row[x]*row[x|1<<k]<0 for row in vals)];assert len(miss)==8
ass=[(1+h*N+y)*(1 if vals[h][y^s]>0 else -1) for h,s in enumerate(rows) for y in range(N)];ass += [v*(1 if e in miss else -1) for e,v in E.items()]
with Solver(name='cadical195',bootstrap_with=cl) as sol:assert sol.solve(assumptions=ass)
print('positive-control 440 witness PASS',len(cl),nv,miss)
for t in [6,7]:
 cl,nv,E,_=formula((0,)*7,7,t)
 with Solver(name='cadical195',bootstrap_with=cl) as s:assert not s.solve()
 print('uniform negative control PASS',t,len(cl))
