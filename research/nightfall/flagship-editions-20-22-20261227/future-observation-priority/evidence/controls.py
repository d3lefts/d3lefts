"""Exhaustive small controls plus an exact polynomial check of the channel action.
Uses the Python 3 standard library only. Complex quantities below are handled
as integer pairs. Formal z^k and conjugate(z)^k reduce by |z|=1.
"""
if not __debug__: raise SystemExit("Assertions required")

def opt(n, requirements, Q):
    costs=[n+1]*(Q+1)
    for x in range(1<<n):
        r=min(Q, min((x & s).bit_count() for s in requirements))
        if x.bit_count()<costs[r]: costs[r]=x.bit_count()
    for i in range(Q-1,0,-1): costs[i]=min(costs[i],costs[i+1])
    return costs[1:]

def runs(width): return [sum(1<<((j+k)%15) for k in range(width)) for j in range(15)]
o=opt(15,runs(11),9)
p=opt(15,runs(11)+runs(9),9)
for q in range(1,10):
    assert (o[q-1],p[q-1])==((15*q+10)//11,(15*q+8)//9)
print("32768 cyclic menus. Baseline",o,"extended",p)
print("Differences",[y-x for x,y in zip(o,p)])
# Multicover on a disjoint component. Check all menus and exact half
# weighting at the spike using twice the weights, with a dual check.
count=0
for Q in range(1,10):
    for k in range(1,Q+1):
        n=2*Q-k+int(k==Q)
        L=(1<<k)-1
        A=(1<<Q)-1
        E=L | (((1<<(Q-k))-1)<<Q)
        D=(1<<n)-1
        C=D-1
        m=opt(n,[A,E,D],Q)
        u=opt(n,[A,E,D,C],Q)
        for q in range(1,Q+1):
            assert m[q-1]==q+max(0,q-k)
            assert u[q-1]-m[q-1]==int(q==k)
            count+=1
        if k<Q:
            # Relative to buying the k common labels, halve label 0
            # and add half of one private label on each side.
            twice=[2 if i<k else 0 for i in range(n)]
            twice[0]=twice[k]=twice[Q]=1
            assert min(sum(v for i,v in enumerate(twice) if r>>i&1) for r in (A,E,C))==2*k
            assert sum(twice)==2*k+1
            assert sum(max(0,sum((r>>i)&1 for r in (A,E,C))-2) for i in range(n))==k-1
print("Pulse gadgets checked for all 1 <= k <= Q <= 9, all",count,"budget cases.")
# Row, col -> (real,imag,exponent). Store 2A_z, 2B.
A={(0,0):(1,1,0),(0,1):(1,-1,0),(1,0):(1,-1,0),(1,1):(1,1,0),(2,2):(2,0,1)}
B={(0,3):(2,0,0)}
def pull(target):
    out={}
    for M in (A,B):
        for (r,i),(a,b,j) in M.items():
            for (s,l),(c,d,k) in M.items():
                if r!=s^target: continue
                key=i,l,k-j
                g,h=out.get(key,(0,0))
                out[key]=g+a*c+b*d,h+a*d-b*c
    return {v:a for v,a in out.items() if a!=(0,0)}
assert pull(0)=={(i,i,0):(4,0) for i in range(4)}
assert pull(1)=={(0,1,0):(4,0),(1,0,0):(4,0)}
# Selector fixed in a y branch, X_a=1. Encode +1 by 0, -1 by 1.
P=[[(x,x^s) for x in (0,1)] for s in (0,1)]
for axis in (0,1): assert all(sorted(v[axis] for v in T)==[0,1] for T in P)
assert [sum((-1)**y for x,y in T if x==0) for T in P]==[1,-1]
print('PASS all phases, trace preservation, X_a pullback, product-basis parity witness.')

