"""Exact finite checks for full-state activation. Standalone, Python standard library.
The checker compares direct trajectory fibers to the manuscript's predicted ranks,
checks all fixed-action permutations, and tests sharp budget/horizon attainment.
"""
from itertools import product
from collections import defaultdict
from random import Random

def advance(s, act):
    c,a,b,*x=s; w,u,g=act
    return (c^a^((1-g)*b)^w, a^x[0], b^((1-u)*x[0]), x[-1]^c,*x[:-1])

def run(s,T,policy):
    records=[s[0]]; actions=[]
    for t in range(T):
        act=policy(tuple(records),tuple(actions),t)
        actions.append(act);s=advance(s,act);records.append(s[0])
    return tuple(records),tuple(actions)

def rank(rows):
    basis={}
    for v in rows:
        while v:
            p=v.bit_length()-1
            if p in basis:v^=basis[p]
            else:basis[p]=v;break
    return len(basis)

def row_ranks(h,L):
    records,acts=h
    rows=[];rhs=[]
    offset=[0]*L
    sum_a=sum_b=0;off_a=off_b=0
    for t,(w,u,g) in enumerate(acts):
        row=1|((1-g)<<1)|((sum_a^((1-g)*sum_b))<<2)
        rows.append(row)
        rhs.append(records[t+1]^records[t]^w^off_a^((1-g)*off_b))
        bit=1<<((-t)%L)
        sum_a^=bit;off_a^=offset[0]
        if not u:sum_b^=bit;off_b^=offset[0]
        offset=[offset[-1]^records[t]]+offset[:-1]
    return rank(rows),rank([v&3 for v in rows]),rows,rhs

def bits_int(s):return sum(x<<i for i,x in enumerate(s))

def best_word(L,T,B):
    k=min(B,L+1,T-1)
    if k<=L:return tuple((0,int(t<k),0) for t in range(T))
    return tuple((0,int(t<L),int(t==L+1)) for t in range(T))

np=ns=npol=ntr=nfib=nopt=0
for L in range(2,10):
    states=list(product((0,1),repeat=L+3));ns+=len(states)
    for act in product((0,1),repeat=3):
        assert len({advance(s,act) for s in states})==len(states)
        np+=len(states)
    # Every stage of the analytic optimal recovery schedule, with actual transcript groups.
    for T in range(1,L+4):
        for B in range(L+3):
            word=best_word(L,T,B)
            assert sum(u+g for w,u,g in word)<=B
            hist={run(s,T,lambda c,a,t:word[t]) for s in states}
            assert len(hist)==2**(2+min(B,L+1,T-1))
            nopt+=1
    # Exact independent enumeration of reachable transcript fibers under adaptive policies.
    rng=Random(613+L);policies=[]
    for T in (1,2,L+1,L+2,2*L+2):
        policies += [(T,lambda c,a,t:(c[-1], c[-1]^c[0],sum(c)%2)),
                     (T,lambda c,a,t:(t%2,c[-1],c[-1]^(t%2))),
                     (T,lambda c,a,t:(0,0,1)),(T,lambda c,a,t:(0,1,0))]
        for _ in range(3):
            word=tuple(tuple(rng.randrange(2) for _ in range(3)) for t in range(T))
            policies.append((T,lambda c,a,t,word=word:word[t]))
    if L<=4:
        for word in product(tuple((0,u,g) for u,g in product((0,1),repeat=2)),repeat=3):
            policies.append((3,lambda c,a,t,word=word:word[t]))
    for T,policy in policies:
        groups=defaultdict(list);npol+=1
        for s in states:groups[run(s,T,policy)].append(s);ntr+=1
        for h,members in groups.items():
            r,rb,rows,rhs=row_ranks(h,L)
            assert len(members)==2**(L+2-r)
            assert len({s[3:] for s in members})==2**(L-r+rb)
            assert len(members)//len({s[3:] for s in members})==2**(2-rb)
            B=sum(u+g for w,u,g in h[1]);assert r<=min(T,L+2,1+B)
            assert all(s[0]==h[0][0] and all((bits_int(s[1:])&d).bit_count()%2==b for d,b in zip(rows,rhs)) for s in members)
            nfib+=1
print(f'fixed-action permutation evaluations: {np}; distinct initial states: {ns}')
print(f'optimal budget/horizon pairs: {nopt}')
print(f'policy/horizon instances: {npol}; trajectory evaluations: {ntr}; exact posterior fibers: {nfib}')
print('PASS')
