"""Check Appendix B tables emitted by the v4 program. Requires Python 3.10+.
Search only for disjoint two-word traces by ordinary graph matching first.
Write one matching certificate per table. Stop if any matching is missing.
Input enumeration and marked-set representatives come from v4.
"""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
import sys,csv
from pathlib import Path
if not __debug__: raise SystemExit("Use normal Python with assertions.")
v4=Path(sys.argv[1])
marks=[None]
for line in (v4/'verify/grid/boundary/d2.in').read_text().splitlines():
 s,*r=map(int,line.split());marks.append(set(r[:s]))
words=list(product(range(3),repeat=5))
def mask(a):return sum(1<<i for i in a)
cells=[mask(i for i,x in enumerate(words) if (x[j],x[k])==(a,b))
       for j,k in combinations(range(5),2) for a,b in product(range(3),repeat=2)]
plain=[[]]+[[e for e in cells if not e&mask(S)] for S in marks[1:]]
def matching(pool,r,edges):
    # On the two-word graph, if one vertex has degree 1, an optimal
    # matching can be chosen to pair it with its only neighbor.
    adj={1<<v:0 for v in pool}
    for pair in edges:
        i=pair&-pair;j=pair-i
        adj[i]|=j;adj[j]|=i
    @lru_cache(None)
    def visit(live,need):
        if need==0:return ()
        if live.bit_count()<need*2:return None
        a=min((i for i in adj if i&live),key=lambda i:(adj[i]&live).bit_count())
        neighbors=adj[a]&live
        nxt=live-a
        if not neighbors:return visit(nxt,need)
        while neighbors:
            b=neighbors&-neighbors;neighbors-=b
            witness=visit(nxt-b,need-1)
            if witness is not None:return (a+b,)+witness
        return visit(nxt,need) if (adj[a]&live).bit_count()>1 else None
    return visit(mask(pool),r)
tot=Counter()
seen=set()
with open(sys.argv[2]) as stream,open(sys.argv[3],'w',newline='') as fout:
 writer=csv.writer(fout,lineterminator='\n');writer.writerow(['orbit','marked_words','other_words','matching_cells'])
 for line in stream:
    *row,end=map(int,line.split()); assert 1<=-end<len(marks)
    S=marks[-end]; k=10-len(S)
    assert 0<=min(row)<=max(row)<243 and len(set(row))==len(row)==17-len(S) and S.isdisjoint(row)
    pool=mask(row); assert (end,pool) not in seen; seen.add((end,pool))
    hits={e&pool for e in plain[-end]}
    assert min(e.bit_count() for e in hits)>=2
    ok=matching(row,k,[e for e in hits if e.bit_count()==2])
    assert ok is not None and len(ok)==k
    ids=[next(i for i,e in enumerate(cells) if e&pool==pair and not e&mask(S)) for pair in ok]
    writer.writerow([-end,*[' '.join(str(x) for x in sorted(group)) for group in [S,row,ids]]])
    tot[len(S),True]+=1
assert len(seen)==16420
for s in (4,5,6):
 print('marked',s,'pair-trace matching',tot[s,True],'larger traces needed',tot[s,False])
assert [sum(tot[s,x] for x in (False,True)) for s in (4,5,6)]==[182,2762,13476]

