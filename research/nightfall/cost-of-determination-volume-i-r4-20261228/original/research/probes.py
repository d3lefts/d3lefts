"""First-jet clock records. Exhibit 36 actual directions and adverse signals.
Independently minimize set covers on every critical layer by branching."""
from itertools import combinations
from functools import lru_cache
import sympy as s
V=range(9)
pairs=list(combinations(V,2))
def block(t,v):
    n=s.Matrix([0,-t,1,0]);m=s.Matrix([t,-t*t,0,1])
    return (s.eye(3)*v.dot(v)-v*v.T)*(n[1:,:]*m.T-m[1:,:]*n.T)
for i,j in pairs:
    v=s.Matrix([-i,1,0]);T=[block(t,v) for t in V]
    z=T[i].col_join(T[j]).nullspace()[0]
    assert {k for k in V if T[k]*z==s.zeros(3,1)}=={i,j}
    assert all(T[i].col_join(T[j]).col_join(T[t]).rank()==4 for t in V if t not in (i,j))
print('36 rational adverse directions and responses, 252 third readings')
U=[(1<<i)|(1<<j) for i,j in pairs]
for q in range(1,8):
    item=[p for p in range(512) if p.bit_count()==q+1]
    hit=[sum(1<<j for j,p in enumerate(item) if p&u==u) for u in U]
    choices=[[j for j,u in enumerate(U) if p&u==u] for p in item]
    @lru_cache(None)
    def feasible(L,k):
        if not L:return True
        if not k:return False
        size=L.bit_count()
        if k*max((h&L).bit_count() for h in hit)<size:return False
        i=(L&-L).bit_length()-1
        for u in sorted(choices[i],key=lambda j:-(hit[j]&L).bit_count()):
            if feasible(L&~hit[u],k-1):return True
        return False
    ans=sum(i%q==j%q for i,j in pairs)
    assert all(any(i%q==j%q and u&p==u for u,(i,j) in zip(U,pairs)) for p in item)
    # Vertex relabeling lets us prescribe one selected edge in any nonempty cover.
    remain=((1<<len(item))-1)&~hit[0]
    if ans>1:assert not feasible(remain,ans-2)
    else:assert len(item)>0
    costs=[min((p&~u).bit_count()for u in U) for p in range(512)]
    assert all(t==max(0,i.bit_count()-2) for i,t in enumerate(costs))
    print('demand, price, proof',q,q+2,ans)
