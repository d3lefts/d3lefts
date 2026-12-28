"""Emit human-readable prices, purchases and an explicit failing pattern for each menu.
Run after verify.py. This is an extraction tool, not an independent proof checker.
"""
from pathlib import Path
import verify as v
import json,csv,contextlib,io,sys
root=Path(__file__).resolve().parent.parent
folder=Path(sys.argv[1]) if len(sys.argv)>1 else root/'work/tables'
folder.mkdir(parents=True,exist_ok=True)
d=json.loads((root/'check/thresholds.json').read_text())
def sites(mask):return ''.join(str(i+1)for i in range(9)if mask>>i&1)
def fmt(ms):return ' '.join(sites(x) for x in sorted(ms))
def write(name,rows):
    with (folder/name).open('w',encoding='utf8',newline='')as f:csv.writer(f,lineterminator='\n').writerows(rows)
C={}
for r in v.R:
    C[frozenset(x for x in v.M if x&r==r)]=['identity',sites(r),'8/17']
raw=d['lower']['terms']
assert len(set((m,a,b)for m,a,b,h in raw if h))==len(raw)==46
obs=v.observable(4,raw)
base={m for m in v.M if any(v.sub(s,m) and g for _,g,_,s in obs)}
for p,mv in v.actions:
    C.setdefault(frozenset(mv[t]for t in base),[str(p[0]+1)+' to '+str(p[4]+1),' '.join(str(i+1)for i in p),'2113508/4754535'])
assert len(C)==45
blocklist=[['Cut','Program','Rectangle or permuted sites 1 to 9','Strict half gap','Separating reports as space-delimited site strings']]
for i,(c,r) in enumerate(C.items(),1):blocklist.append([i,*r,fmt(c)])
write('separating_sets.csv',blocklist)
ledger=[['q','s plus 2t','Static cost','One-call cost','Difference','One critical cut','Example failing deletion of q reports','Optimal one-call purchase as site strings']]
for k in range(1,23):
    reg=set(d['menus'][str(k)])
    choices=[(j,reg&c)for j,c in enumerate(C,1)if len(reg&c)==k]
    assert choices and all(len(reg&c)>=k for c in C)
    j,critical=choices[-1]
    static=max(3*k,9*k-48)
    ledger.append([k,k-1,static,len(reg),len(reg)-static,j,fmt(critical),fmt(reg)])
write('purchases.csv',ledger)
print('PASS explicit failing deletion and matching table for every finite budget')

