"""Check integer values on the full degree-d simplex, no generator imports."""
from itertools import combinations_with_replacement
from math import prod,comb
from pathlib import Path
import json

def audit(Q):
    p,n,d=Q['p'],Q['n'],len(Q['target'])
    assert Q['denom']>0
    for s,k,i,v,j,w,c in Q['rows']:
        assert 0<=i<n and 0<=j<n and 0<=s<p
        assert min(k,v,w)>=0 and k+v+w==d and c!=0
    count=0
    for I in combinations_with_replacement(range(n),d):
        x=[I.count(i) for i in range(n)]
        axes=[sum(r*t**s for t,r in enumerate(x,1)) for s in range(p)]
        lhs=Q['denom']*prod(axes[l] for l in Q['target'])
        rhs=sum(c*axes[s]**k*x[i]**v*x[j]**w for s,k,i,v,j,w,c in Q['rows'])
        if lhs!=rhs:return False
        count+=1
    assert count==comb(n+d-1,d)
    return True

if __name__=='__main__':
    proofs=json.loads(Path('lower.json').read_text())
    assert [(r['p'],r['n'],r['target']) for r in proofs]==[(3,6,[0,0,1,1,2]),(4,9,[0,1,2,3])]
    for r in proofs:
        assert audit(r)
        r['rows'][0][-1]+=1
        assert not audit(r)
        print('PASS p',r['p'],'n',r['n'],'and one corrupted certificate rejected')
