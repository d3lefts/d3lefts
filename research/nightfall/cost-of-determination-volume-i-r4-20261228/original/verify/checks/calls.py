"""Test the small menus directly and check the orientation witness."""
from pathlib import Path
from itertools import product
import sys,json,contextlib,io
from sympy import Matrix,I,symbols,eye,Rational,expand
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'grid/calculations/NIGHTFALL_20/check'))
import verify as v
new=json.loads((v.D/'thresholds.json').read_text())
old=json.loads((v.D.parent/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())
with contextlib.redirect_stdout(io.StringIO()):
    cuts=v.lower(new['lower'])
G=[sum(1<<(3*i+j) for j in range(3)) for i in range(3)]
menus=[]
for groups in [G,[73*(1<<i) for i in range(3)]]:
    menus+=list(product(*[[511^r]+[(511^r)|1<<i for i in v.sites(r)] for r in groups]))
assert len({tuple(sorted(m)) for m in menus})==128
survive=[m for m in menus if all(set(m)&cut for cut in cuts)]
assert len(survive)==54 and all(all(t.bit_count()==7 for t in m) for m in survive)
print('128 static optima, 74 excluded by one-call lower witnesses')
for c in cuts:
    assert len([m for m in c if sum(v.sub(t,m) for t in v.R)==3])==6
opts={1:[{r|3 if r&3 else r for r in v.R}],4:[]}
for e in old['upper']:
    supports=v.upper(e)
    for p,per in v.actions:
        if p[0]==0 and p[e['second']] in opts:
            opts[p[e['second']]].append({per[k] for k in supports})
ports=set()
for p,per in v.actions:
    for a in opts:
        for m in survive:
            assert any(all(any(v.sub(per[k],t) for t in m) for k in option) for option in opts[a])
        ports.add((p[0],p[a]))
assert len(ports)==72
print('supported readouts for',len(ports)*len(survive),'ordered call and triple combinations')
U=Matrix([[(1+I)/2,(1-I)/2,0],[(1-I)/2,(1+I)/2,0],[0,0,(-3+4*I)/5]])
S=Matrix([[1,0,0],[0,0,1],[0,1,0]])
t=symbols('t')
assert (U.H*U-eye(3)).applyfunc(expand)==eye(3)*0
assert expand((t*eye(3)-U.H*S*U*S).det()-(t-1)*(t*t+3*t/10+1))==0
assert 3+2*10*Rational(-3,20)==0
print('quiet-space characteristic polynomial and zero overlap confirmed')

