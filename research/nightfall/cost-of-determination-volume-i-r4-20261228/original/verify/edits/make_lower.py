"""Build rational span witnesses for one missing monomial per endpoint."""
from itertools import combinations, combinations_with_replacement as multisets
from collections import Counter,defaultdict
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
from input.planes import reduce_row
import json
def prod(forms,initial=()):
    a={initial:1}
    for f in forms:
        b=Counter()
        for I,x in a.items():
            for i,y in enumerate(f):
                b[tuple(sorted((*I,i)))]+=x*y
        a=b
    return a
def build(p,n,target):
    d=len(target)
    axes=[[i**s for i in range(1,n+1)] for s in range(p)]
    V=[]
    for k in range(1,d-1):
        for v in range(1,d-k):
            for i,j in combinations(range(n),2):
                for s,fs in enumerate(axes):
                    row=prod([fs]*k,(i,)*v+(j,)*(d-k-v))
                    V.append(((s,k,i,v,j,d-k-v),row))
    # Solve for a combination on support >= 3. Pure edits take care of the rest.
    system=defaultdict(dict)
    for l,(_,row) in enumerate(V):
        for I,x in row.items():
            if len(set(I))>=3:system[I][l]=x
    goal=prod([axes[s] for s in target])
    for I,row in system.items():row[len(V)]=-goal[I]
    piv={}
    for row in sorted(system.values(),key=len):reduce_row(piv,row)
    assert len(V) not in piv
    solution={len(V):Fraction(1)}
    for k,row in sorted(piv.items(),reverse=True):
        solution[k]=-sum((x*solution.get(u,0) for u,x in row.items()),Fraction(0))/row[k]
    denom=lcm(*(v.denominator for v in solution.values()))
    resid={I:x*denom for I,x in goal.items()}
    rows=[]
    for i,(idx,row) in enumerate(V):
        value=int(denom*solution.get(i,0))
        if not value:continue
        rows.append([*idx,value])
        for I,x in row.items():resid[I]-=value*x
    for I,x in resid.items():
        if x:
            assert len(set(I))<=2
            i,j=min(I),max(I)
            v=I.count(i)
            rows.append([0,0,i,v,j,d-v,x])
    print('dual',p,n,d,len(rows),'terms',denom.bit_length(),'denominator bits',flush=True)
    return dict(p=p,n=n,target=target,denom=denom,rows=rows)
if __name__=='__main__':
    out=[build(3,6,[0,0,1,1,2]),build(4,9,[0,1,2,3])]
    Path('lower.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
