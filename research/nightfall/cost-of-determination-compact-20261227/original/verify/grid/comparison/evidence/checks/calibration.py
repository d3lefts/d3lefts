"""Reverse reduction. Enumerate auxiliary bundles and also delete each label."""
from itertools import product
if not __debug__:raise RuntimeError("Assertions are required")
gcount=0;count=0;minimal=0
for g in product(range(3),repeat=8):
    if not all(g[a]<=g[b] for a,b in product(range(8),repeat=2) if a&b==a):continue
    gcount+=1
    K=1+2*g[-1]
    targets=[0]+[e for e in range(1,8) if all(g[e]>g[d] for d in range(e) if d&e==d)]
    # Report bit for the public message -1 (anchor) or i (a requested witness).
    def bit(e,i,v):return v if i==-1 or not e>>i&1 else 0
    table=[]
    for mask in range(1,1<<len(targets)):
        selected=[e for j,e in enumerate(targets) if mask>>j&1]
        available=sum(1<<i for i in range(3) if any(bit(e,i,0)!=bit(e,i,1) for e in selected))
        assert any(bit(e,-1,0)!=bit(e,-1,1) for e in selected)
        table.append((sum(K-g[e] for e in selected),mask,available))
    for U in range(8):
        v=min(c for c,m,A in table if A&U==U)
        assert K-v==g[7^U]
        count+=1
    for j,e in enumerate(targets):
        U=7^e
        assert all(c>K-g[e] for c,m,A in table if A&U==U and not m>>j&1)
        minimal+=1
print("PASS",gcount,"profiles,",count,"list costs including empty list,",minimal,"essential-label deletions")
