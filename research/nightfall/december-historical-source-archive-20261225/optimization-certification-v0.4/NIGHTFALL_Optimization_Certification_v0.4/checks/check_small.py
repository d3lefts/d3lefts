"""Exact full-coordinate decision games, pure decompositions, and facet order controls."""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import json,sys

root=Path(__file__).resolve().parents[1]/'certificates'
def bits(S):
    while S:
        a=S&-S
        yield a
        S^=a

def games(n,facets):
    full=(1<<n)-1
    # Each nonzero indicator counts as one on its vertex. Each alternative
    # is the complement of a facet and has cost zero or one.
    sets=[e for e in range(1<<n)]
    good=[next((i for i,F in enumerate(facets) if e&F==e),None) for e in sets]
    choice={}
    @lru_cache(None)
    def dp(on,free):
        if good[on] is None:
            # No accepting completion. Every label has score one.
            return (-1,0)
        if good[on|free] is not None:
            return (0,0)
        a=w=n+1
        for b in bits(free):
            az,wz=dp(on,free^b)
            an,wn=dp(on|b,free^b)
            assert az>=0
            a=min(a,max(1+az,an))
            z=max(1+wz,wn)
            if z<w:
                w=z
                choice[on,free]=b
        return a,w
    ans=dp(0,full)
    def export(on,free):
        if good[on] is None:
            return {'edge':1,'loss':1}
        if good[on|free] is not None:
            return {'edge':good[on|free]+1,'loss':0}
        b=choice[on,free]
        return {'test':b.bit_length(),'zero':export(on,free^b),'nonzero':export(on|b,free^b)}
    tab=export(0,full)
    dp.cache_clear()
    return ans,tab

def replay_tree(n,F,tab):
    worst_yes=worst=0
    for x in range(1<<n):
        node=tab
        cost=known=0
        while 'test' in node:
            i=node['test']
            assert 1<=i<=n
            a=1<<(i-1)
            assert not (known&a)
            known |= a
            if x&a:
                node=node['nonzero']
            else:
                cost+=1
                node=node['zero']
        losses=[int(bool(x & ~mask)) for mask in F]
        assert 1<=node['edge']<=len(F)
        assert node['loss']==losses[node['edge']-1]==min(losses)
        if not node['loss']:worst_yes=max(worst_yes,cost)
        worst=max(worst,cost)
    return worst_yes,worst

@lru_cache(None)
def vd(family):
    if len(family)==1:
        return True
    total=0
    for f in family:total|=f
    for v in bits(total):
        deletion=tuple(f for f in family if not f&v)
        link=tuple(f^v for f in family if f&v)
        if not all(any(l&g==l for g in deletion) for l in link):continue
        if vd(deletion) and vd(link):
            return True
    return False

def shelling_search(F):
    """Find a facet ordering from left to right. Precompute all sets of
    earlier facets whose intersection must be covered by an earlier ridge."""
    needs=[]
    for i,f in enumerate(F):
        req=[]
        for j,g in enumerate(F):
            if i==j:continue
            common=f&g
            possible=sum(1<<k for k,h in enumerate(F) if k!=i and
                         (f&h).bit_count()==f.bit_count()-1 and (common&h)==common)
            req.append((1<<j,possible))
        needs.append(req)
    allf=(1<<len(F))-1
    @lru_cache(None)
    def search(S):
        if S==allf:return True
        for i,row in enumerate(needs):
            b=1<<i
            if S&b:continue
            if all((not (S&j)) or S&candidates for j,candidates in row):
                if search(S|b):return True
        return False
    val=search(0)
    states=search.cache_info().currsize
    search.cache_clear()
    return val,states

def audit8():
    F=[sum(1<<(int(q)-1) for q in word) for word in (root/'facets.txt').read_text().split()]
    costs,tree=games(8,F)
    assert costs==(6,6)
    p=root/'tree8.json'
    if sys.argv[1:]==['--write']:
        p.write_text(json.dumps(tree,separators=(',',':'))+'\n')
    loaded=json.loads(p.read_text())
    assert loaded==tree and replay_tree(8,F,loaded)==costs
    assert not vd(tuple(sorted(F)))
    shellable,states=shelling_search(F)
    assert not shellable
    print('PASS 8-vertex coordinate costs',costs,'tree replay 256 inputs, VD false, shellable false, visited subsets',states)
    # Controls: the tetrahedral sphere has no exposed edge yet is shellable.
    tet=[7,11,13,14]
    assert vd(tuple(tet)) and shelling_search(tet)[0] and games(4,tet)[0]==(1,1)
    disk=tet[:-1]
    assert vd(tuple(disk)) and shelling_search(disk)[0] and games(4,disk)[0]==(1,1)
    print('PASS sphere and disk controls')

def audit5():
    checked=hit=0
    for d in range(5):
        opts=[sum(f) for f in combinations([1,2,4,8,16],d)]
        for h in range(1,1<<len(opts)):
            F=tuple(sorted(x for j,x in enumerate(opts) if h>>j&1))
            (a,w),tree=games(5,F)
            assert (a,w)==replay_tree(5,F,tree)
            assert (a==5-d)==vd(F) and a==w
            checked+=1
            hit+=int(a==5-d)
    assert checked==2109
    print('PASS',checked,'pure families on five labelled coordinates, width attained',hit,'strict',checked-hit)
if __name__=='__main__':
    assert __debug__
    audit8()
    audit5()
