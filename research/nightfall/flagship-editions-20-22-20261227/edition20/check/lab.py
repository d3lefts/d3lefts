"""Build the self-contained erasure experiment from the verified witness data."""
import json, itertools, io, contextlib
import verify as v
from pathlib import Path
root=Path(__file__).resolve().parent.parent
obj=json.loads((root/'check/thresholds.json').read_text())
original=json.loads((root/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())
choices={1:{v.maxterms({r|3 if r&3 else r for r in v.R})},4:set()}
for case in obj['upper']+original['upper']:
    ss=v.upper(case)
    for p,perm in v.actions:
        if p[0]==0 and p[case['second']] in choices:
            choices[p[case['second']]].add(v.maxterms({perm[x]for x in ss}))
with contextlib.redirect_stdout(io.StringIO()):cuts=v.lower(obj['lower'])
views=[];seen=set()
for a in (1,4):
    for p,tr in v.actions:
        pair=(p[0]+1,p[a]+1)
        if pair not in seen:
            seen.add(pair)
            views.append([*pair,a,[sum(1<<p.index(i) for i in v.sites(m)) for m in range(512)]])
if len(views)!=72:raise ValueError
families=[sorted(m for m in v.M if v.sub(r,m))for r in v.R]+sorted(sorted(a) for a in cuts)
ordered=[]
k=v.observable(4,obj['lower']['terms'])
hit={m for m in v.M if any(h and v.sub(a,m)for _,h,_,a in k)}
for _,mv in v.actions:
    row=sorted(mv[i]for i in hit)
    if row not in ordered:ordered.append(row)
assert sorted(ordered)==families[9:]
families=families[:9]+ordered
for q,purchase in obj['menus'].items():
    assert min(len(set(purchase)&set(c)) for c in families)==int(q)
data={'menus':obj['menus'],'cuts':families,'rect':v.R,'views':sorted(views),'choices':{a:sorted(rows)for a,rows in choices.items()}}
page=(root/'lab/experiment.tpl').read_text().replace('___DATA___',json.dumps(data,separators=(',',':')))
(root/'lab/NIGHTFALL_Observation_Lab_20.html').write_text(page)
print('Lab has',len(views),'interventions,',len(families),'obstruction sets,',len(obj['menus']),'menus,',len(page),'characters')

