"""Exact falsification of the rotating cancellation network; no third-party dependencies.
Run python3 -I check_single_trajectory.py. Truth-table trajectories versus analytical fibers.
"""
from itertools import product
from collections import defaultdict
from random import Random

def step(s,w,u):
    c,a,b,*x=s
    # S sends coordinate j to j+1 mod L, feedback XORs the first output.
    return (c^a^b^w,a^x[0],b^((1-u)*x[0]),x[-1]^c,*x[:-1])

def run(s,T,policy):
    records=[s[0]]; actions=[]
    for t in range(T):
        w,u=policy(tuple(records),tuple(actions),t)
        actions.append((w,u));s=step(s,w,u);records.append(s[0])
    return tuple(records),tuple(actions)

def predicted_fiber(h,L):
    c,acts=h; T=len(acts)
    v=c[0]^c[1]^acts[0][0]
    # Independently track the original coordinate labels and accumulated XOR offsets.
    origin=list(range(L));offset=[0]*L; known={}
    for t in range(T-1):
        w,u=acts[t]; delta=c[t+2]^c[t]^w^acts[t+1][0]
        if u:
            j=origin[0]; val=delta^offset[0]
            assert j not in known or known[j]==val
            known[j]=val
        else:assert delta==0
        origin=origin[-1:]+origin[:-1];offset=[offset[-1]^c[t]]+offset[:-1]
    return v,known

Nperm=Nstates=Npol=Nfib=Ntraj=0
for L in range(2,10):
    states=list(product((0,1),repeat=L+3));Nstates+=len(states)
    for w,u in product((0,1),repeat=2):
        assert len({step(s,w,u) for s in states})==len(states);Nperm+=len(states)
    # Constant policies compare global and local contextual equivalence by fixing the other blocks.
    for active in (0,1):
        p=lambda c,a,t:(0,active)
        hist={s:run(s,L+1,p)[0] for s in states}
        assert len(set(hist.values()))==2**(2+active*L)
        blocks=[(0,),(1,),(2,),tuple(range(3,L+3))]
        for block,dim in zip(blocks,(1,1,1,L*active)):
            context=defaultdict(set)
            for s,h in hist.items():
                context[tuple(v for i,v in enumerate(s) if i not in block)].add(h)
            assert {len(v) for v in context.values()}=={2**dim}
    # Closure via brute individual differences: iterate signatures from local records.
    # For the register x, each input is a tuple (kept at one node).
    nodes=[[(0,),(1,)] for _ in range(3)]+[list(product((0,1),repeat=L))]
    samples=[(s[:1],s[1:2],s[2:3],s[3:]) for s in states]
    labels=[{x:(x[0] if i==0 else 0) for x in vs} for i,vs in enumerate(nodes)]
    while True:
        nxt=[]
        for j,vs in enumerate(nodes):
            signatures={x:[] for x in vs}
            contexts=list(product(*(nodes[i] if i!=j else [None] for i in range(4))))
            for context in contexts:
                for x in vs:
                    s=list(context);s[j]=x;flat=sum(s,())
                    c,a,b,*xs=step(flat,0,0)
                    out=((c,),(a,),(b,),tuple(xs))
                    signatures[x].append(tuple(labels[i][v] for i,v in enumerate(out)))
            ids={};new={}
            for x in vs:
                key=(labels[j][x],tuple(signatures[x]));new[x]=ids.setdefault(key,len(ids))
            nxt.append(new)
        if all(a==b for a,b in zip(labels,nxt)):break
        labels=nxt
    assert [len(set(l.values())) for l in labels]==[2,2,2,2**L]
    rng=Random(425+L)
    policies=[]
    for T in (1,2,L+1,2*L+2):
        policies.extend([(T,lambda c,a,t:(0,0)),(T,lambda c,a,t:(0,1)),
                         (T,lambda c,a,t:(c[-1],c[-1]^c[0])),
                         (T,lambda c,a,t:(sum(c)%2,(c[-1]^ (t%2))))])
        for _ in range(3):
            word=tuple((rng.randrange(2),rng.randrange(2)) for t in range(T))
            policies.append((T,lambda c,a,t,word=word:word[t]))
    if L<=4:
        for word in product(tuple(product((0,1),repeat=2)),repeat=3):
            policies.append((3,lambda c,a,t,word=word:word[t]))
    for T,policy in policies:
        groups=defaultdict(list);Npol+=1
        for s in states:groups[run(s,T,policy)].append(s);Ntraj+=1
        for h,members in groups.items():
            v,known=predicted_fiber(h,L);d=len(known)
            assert len(members)==2**(L+1-d)
            assert all(s[0]==h[0][0] and s[1]^s[2]==v and all(s[3+j]==x for j,x in known.items()) for s in members)
            assert len({s[3:] for s in members})==2**(L-d)
            # Compare the full actual fiber against its predicted affine description, not only rank.
            Nfib+=1
print(f'fixed-action permutation evaluations: {Nperm}; distinct initial states: {Nstates}')
print('passive/active exact centralized and local minima, passive strong closure: all 8 register lengths (2..9)')
print(f'policy/horizon instances: {Npol}; complete trajectory evaluations: {Ntraj}; exact transcript fibers: {Nfib}')
print('PASS')
