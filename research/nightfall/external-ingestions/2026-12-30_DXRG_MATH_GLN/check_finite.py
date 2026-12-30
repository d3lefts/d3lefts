"""Independent exact checks of DXRG finite witnesses and the tensor moment corollary.
Download the pinned JSON/TSV paths from source-manifest.json into one root first.
"""
import csv
import itertools
import json
import math
import sys
from pathlib import Path
p=Path(sys.argv[1])
r=json.loads((p/'certificates/gln_99gb_export_census_and_rh_cone.json').read_text())
with (p/'certificates/gln_export_census/capacity_by_root.tsv').open() as f:
    t=list(csv.DictReader(f,delimiter='\t'))
c=r['coarsening_capacity_bound']; total=r['mit_solution_export_totals']
rows=[x for x in t if x['name'].startswith('Results.')]
for x in rows:
    raw=int(x['raw_app']); low=int(x['lower_app']); cap=int(x['cap'])
    assert cap==2**30
    assert low==max(0,raw-c['max_filewide_app_interning_collapse'])
    assert int(x['exceeds_cap_by_at_least'])==max(0,low-cap)
bad=[x for x in rows if int(x['lower_app'])>2**30]
assert len(bad)==23 and len(rows)==29
assert total['app_records']-c['coarsening_35bit_distinct_app_buckets']==c['max_filewide_app_interning_collapse']
a=c['proposed_31bit_reallocation']
assert a['app_cap']-total['app_records']==a['app_spare_before_interning']
assert a['lam_cap']-total['lam_records']==a['lam_spare_before_interning']
print('Capacity arithmetic: 23/29 roots over cap; minimum excess',min(int(x['exceeds_cap_by_at_least']) for x in bad))
spine=(p/'certificates/gln_export_census/rh_spine_649_modules.txt').read_text().splitlines()
assert len(spine)==len(set(spine))==649
gamma=list(itertools.product(range(4),repeat=2))
def rho(a,b): return (a%4,-a%4,b%4,-b%4,(a+b)%4,-(a+b)%4)
def rho2(a,b): return (-a%4,a%4,b%4,-b%4,(a+b)%4,-(a+b)%4)
perms=[q for q in itertools.permutations(range(6)) if all(q[i^1]==(q[i]^1) for i in range(6))]
def even(q): return sum(q[i]>q[j] for i in range(6) for j in range(i+1,6))%2==0
for g in gamma:
    assert any(even(q) and tuple(rho(*g)[i] for i in q)==rho2(*g) for q in perms)
glob=[q for q in perms if all(tuple(rho(*g)[i] for i in q)==rho2(*g) for g in gamma)]
assert glob==[(1,0,2,3,4,5)] and not even(glob[0])
print('SO6: all 16 pointwise matches, one common odd match, 48 pairing-preserving permutations')
cases=0
for k in range(1,11):
    u=[(-1)**i.bit_count() for i in range(2**k)]
    moments=[sum(v*i**a for i,v in enumerate(u)) for a in range(k+1)]
    assert moments[:-1]==[0]*k
    assert moments[-1]==(-1)**k*2**(k*(k-1)//2)*math.factorial(k)
    for d in range(1,5):
        for alpha in itertools.product(range(k+1),repeat=d):
            val=math.prod(moments[i] for i in alpha)
            assert val==(moments[-1]**d if alpha==(k,)*d else 0)
            cases+=1
print('Tensor moments: k=1..10, dimensions 1..4;',cases,'exact mixed-moment cases')
