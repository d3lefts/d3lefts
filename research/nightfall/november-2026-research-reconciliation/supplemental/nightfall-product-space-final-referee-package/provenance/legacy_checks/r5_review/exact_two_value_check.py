"""Independent exact enumeration on a nonuniform 2x3x2 product.
Checks the R5 two-valued influence inequality for every Boolean table (4096).
This finite enumeration is NOT a proof for arbitrary products or dimensions.
Python 3, standard library only; no external data or random seeds.
"""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
import json

alph=(2,3,2)
mu=((Q(1,7),Q(6,7)), (Q(1,5),Q(3,10),Q(1,2)), (Q(4,5),Q(1,5)))
pts=list(product(*(range(n) for n in alph)))
n=len(pts); k=len(alph)
weights=[mu[0][x[0]]*mu[1][x[1]]*mu[2][x[2]] for x in pts]
assert sum(weights)==1

# exact conditional averaging, ANOVA decomposition, and conditional-variance influences
subsets=[tuple(i for i in range(k) if mask & (1<<i)) for mask in range(1<<k)]
cond=[]
for S in subsets:
  # E[f|X_S] at every x, linear combination of point values
  rows=[]
  for x in pts:
    den=sum(weights[j] for j,y in enumerate(pts) if all(x[i]==y[i] for i in S))
    rows.append([weights[j]/den if all(x[i]==y[i] for i in S) else Q(0) for j,y in enumerate(pts)])
  cond.append(rows)

min_margin=None
min_ratio=None
count_by_degree={0:0,1:0,2:0,3:0}
for bits in range(1<<n):
  vals=tuple((bits>>j)&1 for j in range(n))
  mean=sum(weights[j]*vals[j] for j in range(n))
  V=sum(weights[j]*(vals[j]-mean)**2 for j in range(n))
  # ANOVA components from E[f|X_S] by Mobius inversion
  CE=[[sum(cond[s][x][j]*vals[j] for j in range(n)) for x in range(n)] for s in range(1<<k)]
  comps=[]
  for s in range(1<<k):
    row=[]
    for x in range(n):
      row.append(sum((-1)**(len(subsets[s])-len(subsets[t]))*CE[t][x]
           for t in range(1<<k) if t&s==t))
    comps.append(row)
  d=max((len(subsets[s]) for s in range(1<<k) if any(comps[s])),default=0)
  count_by_degree[d]+=1
  if V==0:
    assert d==0
    continue
  influences=[]
  for i in range(k):
    # conditional variance = sum p(x) (f(x)-E_i f(x))^2
    other=tuple(j for j in range(k) if j!=i)
    v=Q(0)
    for x in pts:
      fibermean=sum(mu[i][a]*vals[pts.index(tuple((a if j==i else x[j]) for j in range(k)))] for a in range(alph[i]))
      v+=weights[pts.index(x)]*(vals[pts.index(x)]-fibermean)**2
    influences.append(v)
  m=max(influences)
  margin=m*d**3-V
  assert margin>=0,(bits,d,V,m,margin)
  if min_margin is None or margin<min_margin:min_margin=margin
  ratio=m*d**3/V
  if min_ratio is None or ratio<min_ratio:min_ratio=ratio
report={
  'check':'exhaustive_boolean_2x3x2_nonuniform',
  'tables':1<<n,
  'alphabet_sizes':list(alph),
  'laws':[[str(x) for x in law] for law in mu],
  'degree_counts':{str(a):b for a,b in count_by_degree.items()},
  'claim':'max_i I_i(g) >= Var(g) / degree(g)^3',
  'minimum_exact_ratio':str(min_ratio),
  'minimum_exact_margin':str(min_margin),
  'verified':True,
  'scope_warning':'Finite 12-cell enumeration only; not a universal proof.'
}
print(json.dumps(report,sort_keys=True,indent=2))
