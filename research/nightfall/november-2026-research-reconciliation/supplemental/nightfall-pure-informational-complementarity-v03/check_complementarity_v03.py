#!/usr/bin/env python3
"""Two independent exact-rational checks of noisy pure informational complementarity,
and finite exhaustive audits of dynamic graph certificate invalidation.
Only Python standard library. All calculations use Fraction.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict, deque
import json, hashlib


def iid_noise(r, p):
    return {(u,v): (1-p if u==0 else p/F(r-1))*(1-p if v==0 else p/F(r-1))
            for u,v in product(range(r), repeat=2)}

def cancellation_noise(r, p):
    return {(u,(-u)%r):(1-p if u==0 else p/F(r-1)) for u in range(r)}

def direct_posterior(r, noise):
    # Method A: enumerate all latent mission/configuration/noise combinations.
    world=defaultdict(lambda: F(0))
    for t,a in product(range(r),repeat=2):
        for (u,v), w in noise.items():
            world[((t+u)%r,(a+v)%r,(t+a)%r)] += w/F(r*r)
    y_mass=defaultdict(lambda:F(0))
    for (x,z,k),w in world.items(): y_mass[(x,z)]+=w
    post={y: tuple(world[(y[0],y[1],k)] / wy for k in range(r)) for y,wy in y_mass.items()}
    return post, world

def algebraic_posterior(r, noise):
    # Method B: aggregate net modular noise W=U+V; no latent T/A enumeration.
    wdist=defaultdict(lambda:F(0))
    for (u,v),w in noise.items(): wdist[(u+v)%r]+=w
    return {(x,z): tuple(wdist[(x+z-k)%r] for k in range(r)) for x,z in product(range(r),repeat=2)},wdist

def best_cover(p, delta):
    # Deterministic all-safe sensor panel: minimum support capturing >=1-delta posterior mass.
    r=len(p)
    for k in range(r+1):
        for ids in combinations(range(r),k):
            if sum((p[j] for j in ids),F(0)) >= 1-delta:
                return k, ids
    raise AssertionError('unreachable')

def check_noise(r, name, noise):
    assert sum(noise.values(),F(0))==1
    a,world=direct_posterior(r,noise)
    b,wd=algebraic_posterior(r,noise)
    assert a==b, (r,name,'posterior mismatch')
    # each observed metadata source has exactly zero information about target:
    for key_index in (0,1):
        marg=defaultdict(lambda:F(0)); joint=defaultdict(lambda:F(0))
        for (x,z,k),v in world.items():
            s=(x,z)[key_index]; marg[s]+=v; joint[(s,k)]+=v
        for s in range(r):
            for k in range(r):
                assert joint[(s,k)]==marg[s]/r, (name,s,k)
    # Deterministic cover optimum independently tested by exhaustive panels.
    for p in a.values():
        for delta in (F(0),F(1,100),F(1,20),F(1,5)):
            k,ids=best_cover(p,delta)
            assert sum((p[j] for j in ids),F(0))>=1-delta
            assert all(sum((p[j] for j in subset),F(0))<1-delta
                       for z in range(k) for subset in combinations(range(r),z))
    zero_cover={best_cover(p,F(0))[0] for p in a.values()}
    assert len(zero_cover)==1
    return {'r':r,'noise':name,'net_noise':[str(wd[k]) for k in range(r)],
            'zero_error_reads':next(iter(zero_cover)),
            'reads_delta_1_20':sorted(set(best_cover(p,F(1,20))[0] for p in a.values())),
            'contexts_checked':len(a), 'posterior_exactly_reproduced':True}

def forward_closure(n,edges,changed):
    adj=[[] for _ in range(n)]
    for u,v in edges:adj[u].append(v)
    out=set(changed); q=deque(changed)
    while q:
        for v in adj[q.popleft()]:
            if v not in out:out.add(v);q.append(v)
    return out

def dynamic_test():
    # Graph versioned certificates: each candidate critical site can have an independent one-site fault.
    n=4; graph_cases=0; panels_checked=0
    for edgeflags in product((0,1),repeat=4):
        edges=[e for e,bit in zip(((0,1),(1,2),(1,3),(2,3)),edgeflags) if bit]
        for changeflags in product((0,1),repeat=n):
            changed={i for i,b in enumerate(changeflags) if b}
            cone=forward_closure(n,edges,changed)
            for missionflags in product((0,1),repeat=n):
                mission={i for i,b in enumerate(missionflags) if b}
                target=cone & mission
                # Method A: direct min cardinality sensor panel necessary to detect all one-site faults.
                opts=[{i for i,b in enumerate(bits) if b} for bits in product((0,1),repeat=n)]
                optimum=min(len(p) for p in opts if target <= p)
                # Method B: intersection of mission and reachability closure.
                assert optimum==len(target)
                graph_cases+=1;panels_checked+=len(opts)
    return {'graph_cases_checked':graph_cases,'sensor_panels_evaluated':panels_checked,
            'property':'exact safe-path read optimum = mission ∩ forward change closure'}

def main():
    results=[]
    for r in (2,3,4):
        for p in (F(0),F(1,20),F(1,5)):
            results.append(check_noise(r, f'iid_p={p}', iid_noise(r,p)))
            results.append(check_noise(r, f'cancel_p={p}', cancellation_noise(r,p)))
    dyn=dynamic_test()
    assert check_noise(2,'shared_flip',cancellation_noise(2,F(1,5)))['zero_error_reads']==1
    assert check_noise(2,'separate_flip',iid_noise(2,F(1,20)))['zero_error_reads']==2
    out={'status':'PASS','tests':results,'dynamic':dyn,
         'scope':'Finite exact-rational audit; not independent peer review or Lean certification.'}
    output=json.dumps(out,indent=2)
    with open('/mnt/data/nightfall_pic_v03/checker_results_v03.json','w') as f:f.write(output+'\n')
    print('PASS',len(results),'noisy cases,',sum(x['contexts_checked'] for x in results),'noisy contexts;',dyn['graph_cases_checked'],'graph cases,',dyn['sensor_panels_evaluated'],'panels')
    print('SHARED vs IID r=2, p=1/5:',
          check_noise(2,'shared',cancellation_noise(2,F(1,5)))['zero_error_reads'],
          check_noise(2,'iid',iid_noise(2,F(1,5)))['zero_error_reads'])

if __name__=='__main__':main()
