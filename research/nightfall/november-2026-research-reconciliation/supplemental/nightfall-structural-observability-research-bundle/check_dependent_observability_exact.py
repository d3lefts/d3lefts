#!/usr/bin/env python3
"""Independent-source finite rational falsification for block-Gibbs observability.
Finite assertions only; not a universal theorem proof. Python stdlib Fraction.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from collections import defaultdict
import json
from pathlib import Path

seed=20261113
rng=Random(seed)
checks=defaultdict(int)


def require(k, ok, detail=None):
    checks[k]+=1
    if not ok:
        raise AssertionError(f'{k} #{checks[k]}: {detail}')


def states(n): return list(product((-1, 1), repeat=n))

def dimer_law(ts):
    n=2*len(ts)
    return {x: __import__('functools').reduce(lambda a,b:a*b,[(1+t*x[2*j]*x[2*j+1])/4 for j,t in enumerate(ts)],F(1)) for x in states(n)}

def parity_law(n,eps):
    return {x:(1+(1-2*eps)*__import__('math').prod(x))/2**n for x in states(n)}

def conditional(p, pin):
    q={x:w for x,w in p.items() if all(x[i]==v for i,v in pin.items()) and w>0}
    z=sum(q.values(),F(0))
    if z==0: return {}
    return {x:w/z for x,w in q.items()}

def variance(p,f):
    if not p:return F(0)
    mean=sum((w*f[x] for x,w in p.items()),F(0))
    return sum((w*(f[x]-mean)**2 for x,w in p.items()),F(0))

def influence(p,f,B):
    n=len(next(iter(p)))
    keep=[i for i in range(n) if i not in B]
    groups=defaultdict(dict)
    for x,w in p.items():
        key=tuple(x[i] for i in keep)
        groups[key][x]=w
    out=F(0)
    for g in groups.values():
        w=sum(g.values(),F(0)); gg={x:v/w for x,v in g.items()}
        out += w*variance(gg,f)
    return out

def potential(p,f,pin):
    q=conditional(p,pin)
    return sum((influence(q,f,{i}) for i in range(len(next(iter(p)))) if i not in pin),F(0))

def rand_quad(n):
    coefs=[rng.randint(-3,3) for _ in range(1+n+n*(n-1)//2)]
    out={}
    for x in states(n):
        j=0;val=coefs[j];j+=1
        for i in range(n):val+=coefs[j]*x[i];j+=1
        for a,b in combinations(range(n),2):val+=coefs[j]*x[a]*x[b];j+=1
        out[x]=F(val)
    return out

# Exact finite product/dimer tests. The C2 upper 1229 is rational and > analytic 1228.356.
C=F(1229)
examined=[]
for nmodels in (2,3):
    for case in range(26 if nmodels==2 else 8):
        ts=[rng.choice([F(-7,8),F(-3,4),F(-1,2),F(0),F(1,4),F(3,4),F(7,8)]) for _ in range(nmodels)]
        p=dimer_law(ts);n=2*nmodels;f=rand_quad(n)
        B=max(abs(a) for a in f.values());V=variance(p,f)
        I=[influence(p,f,{i}) for i in range(n)]
        G=[influence(p,f,{2*b,2*b+1}) for b in range(nmodels)]
        gamma=min((1-abs(t) for t in ts))
        require('law_normalizes',sum(p.values(),F(0))==1)
        require('site_structural_Q2',V*V<=C*2/gamma*B*B*max(I))
        require('block_Q2',V*V<=C*B*B*max(G))
        require('local_gap_comparison',all(g<= (I[2*b]+I[2*b+1])/(1-abs(ts[b])) for b,g in enumerate(G)))
        require('potential_lower',V<=sum(I,F(0))/gamma)
        require('potential_upper',sum(I,F(0))<=4*V)
        require('block_energy_upper',sum(G,F(0))<=2*V)
        # Verify the exact dependent-law potential drift and immediate squared-risk gain
        for sample in range(8):
            indices=list(range(n));rng.shuffle(indices);size=rng.randrange(n)
            pin={i:rng.choice((-1,1)) for i in indices[:size]}
            q=conditional(p,pin)
            if not q:continue
            j=rng.choice([i for i in range(n) if i not in pin])
            phi=potential(p,f,pin);step=influence(q,f,{j})
            child_phi=F(0);child_risk=F(0);mean_by_state=[]
            for a in (-1,1):
                weight=sum((v for x,v in q.items() if x[j]==a),F(0))
                if not weight:continue
                child=dict(pin);child[j]=a
                child_phi+=weight*potential(p,f,child)
                child_q=conditional(p,child)
                child_risk+=weight*variance(child_q,f)
                mean_by_state.append((weight,sum((v*f[x] for x,v in child_q.items()),F(0))))
            require('exact_potential_descent',child_phi==phi-step)
            actual_gain=variance(q,f)-child_risk
            gain_check=sum((w*u*u for w,u in mean_by_state),F(0))-sum((w*u for w,u in mean_by_state),F(0))**2
            require('variance_value_of_observation',actual_gain==gain_check)
        if case<2:
            examined.append({'n':n,'coupling':[str(t) for t in ts],'variance':str(V),'max_influence':str(max(I)),'variance_over_potential':str(V/sum(I,F(0)) if sum(I,F(0)) else 0)})

# Compute sharp exact dimer spectral gap and ratio against requested form.
for t in [F(0),F(1,4),F(1,2),F(3,4),F(7,8),F(15,16)]:
    p=dimer_law([t]);f={x:F(x[0]+x[1],2) for x in p}
    V=variance(p,f);Mx=max(influence(p,f,{i}) for i in range(2))
    require('dimer_variance_formula',V==(1+t)/2)
    require('dimer_influence_formula',Mx==(1-t*t)/4)
    require('dimer_gamma_sharpness',V**2/Mx==(1+t)/(1-t))
    # g=x+y extremizes the pair single-site heat-bath spectral gap.
    g={x:F(x[0]+x[1]) for x in p}
    require('pair_spectral_gap_attained',sum((influence(p,g,{i}) for i in (0,1)),F(0))==(1-t)*variance(p,g))

# Parity: all strict marginals independent, but all-site resampling influence vanishes with eps.
for n in [3,4,5]:
    for eps in [F(1,4),F(1,16),F(1,64)]:
        p=parity_law(n,eps);f={x:F(x[0]) for x in p}
        require('parity_normalizes',sum(p.values(),F(0))==1)
        require('parity_f_variance',variance(p,f)==1)
        require('parity_site_0',influence(p,f,{0})==4*eps*(1-eps))
        require('parity_other_sites',all(influence(p,f,{i})==0 for i in range(1,n)))
        for k in range(1,n):
            subset=tuple(range(k));counts=defaultdict(lambda:F(0))
            for x,w in p.items():counts[tuple(x[i] for i in subset)]+=w
            require('parity_proper_marginals',all(v==F(1,2**k) for v in counts.values()))

output={'status':'PASS','seed':seed,'assertions':dict(checks),'total_assertions':sum(checks.values()),'examples':examined,'scope':'Exact finite falsification only; analytical proof in separate note'}
Path('/mnt/data/nightfall_dependent_observability/exact_audit.json').write_text(json.dumps(output,indent=2))
print(json.dumps(output,indent=2))
