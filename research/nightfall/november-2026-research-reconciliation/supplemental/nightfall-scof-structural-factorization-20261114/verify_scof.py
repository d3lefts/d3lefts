#!/usr/bin/env python3
"""Independent finite exact-arithmetic audit of the source-compatible ownership factorization.

This program is a finite consistency checker, NOT a universal proof or a Lean certificate.
It reconstructs ANOVA by direct conditionals, compares influences by resampling,
constructs a greedy amplitude cover, and computes owned Hilbert moments separately.
Rational quantities are exact; norm quantities use 60-digit Decimal arithmetic.
"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from itertools import product, combinations
import random, hashlib, json
getcontext().prec = 60
D = lambda x: Decimal(x.numerator)/Decimal(x.denominator) if isinstance(x,F) else Decimal(x)
SQ = lambda x: D(x).sqrt()
TOL = Decimal('1e-45')

def check(name, laws, func):
    n=len(laws)
    supports=[[a for a,p in enumerate(q) if p>0] for q in laws]
    assert all(sum(q)==1 and all(v>=0 for v in q) for q in laws)
    xs=list(product(*supports))
    wt={x:__import__('functools').reduce(lambda a,b:a*b,(laws[i][x[i]] for i in range(n)),F(1)) for x in xs}
    assert sum(wt.values())==1
    f={x:F(func(x)) for x in xs}
    B=max(abs(t) for t in f.values())
    mean=sum((wt[x]*f[x] for x in xs),F(0))
    var=sum((wt[x]*(f[x]-mean)**2 for x in xs),F(0))
    m1={}
    for i in range(n):
        for a in supports[i]:
            m1[i,a]=sum((wt[x]*f[x] for x in xs if x[i]==a),F(0))/laws[i][a]
    m2={}
    for i,j in combinations(range(n),2):
        for a in supports[i]:
            for b in supports[j]:
                m2[i,j,a,b]=sum((wt[x]*f[x] for x in xs if x[i]==a and x[j]==b),F(0))/(laws[i][a]*laws[j][b])
    h1={(i,a):m1[i,a]-mean for i in range(n) for a in supports[i]}
    h2={(i,j,a,b):m2[i,j,a,b]-m1[i,a]-m1[j,b]+mean for i,j in combinations(range(n),2) for a in supports[i] for b in supports[j]}
    for x in xs:
        pred=mean+sum((h1[i,x[i]] for i in range(n)),F(0))+sum((h2[i,j,x[i],x[j]] for i,j in combinations(range(n),2)),F(0))
        assert pred == f[x], (name,'degree not <=2',x,pred,f[x])
    # Separate exact degree-two three-point switching identity and oscillation certificate.
    for x in xs:
        osc=F(0)
        for i in range(n):
            values=[f[x[:i]+(a,)+x[i+1:]] for a in supports[i]]
            osc+=max(values)-min(values)
        assert osc<=16*B,(name,'pointwise 16B oscillation',x,osc,B)
    # Independent original-source switching calculation (deterministic exact rational).
    test_x=xs[:min(3,len(xs))]
    test_y=xs[-min(3,len(xs)):]
    for x in test_x:
        for y in test_y:
            mixed=F(0)
            for bits in product((0,1),repeat=n):
                xx=tuple(x[i] if bits[i] else y[i] for i in range(n))
                mixed+=f[xx]/(2**n)
            discrete_derivative=sum((f[x]-f[x[:i]+(y[i],)+x[i+1:]] for i in range(n)),F(0))
            assert discrete_derivative==3*f[x]-4*mixed+f[y],(name,'switch identity',x,y)
    ai2={i:sum((laws[i][a]*h1[i,a]**2 for a in supports[i]),F(0)) for i in range(n)}
    e={(i,j):sum((laws[i][a]*laws[j][b]*h2[i,j,a,b]**2 for a in supports[i] for b in supports[j]),F(0)) for i,j in combinations(range(n),2)}
    I={i:ai2[i]+sum((e[min(i,j),max(i,j)] for j in range(n) if i!=j),F(0)) for i in range(n)}
    # Independent influence calculation by actual conditional variance and resampling.
    for i in range(n):
        conditional=sum((wt[x]*(f[x]-m1[i,x[i]])**2 for x in xs),F(0))
        # conditional above is variance after conditioning ON i, not variance IN i.
        resample=sum((wt[x]*laws[i][b]*(f[x]-f[x[:i]+(b,)+x[i+1:]])**2/F(2)
                      for x in xs for b in supports[i]),F(0))
        assert resample==I[i],(name,'influence mismatch',i,resample,I[i])
    assert var==sum(ai2.values(),F(0))+sum(e.values(),F(0))
    M=max(I.values(),default=F(0))
    w={(i,j):max(abs(h2[i,j,a,b]) for a in supports[i] for b in supports[j]) for i,j in combinations(range(n),2)}
    # Enumerate all matchings independently of greedy for the 4B source certificate.
    edges=list(w)
    for mask in range(1<<len(edges)):
        matching=[edges[k] for k in range(len(edges)) if mask & (1<<k)]
        vv=[i for edge in matching for i in edge]
        if len(vv)==len(set(vv)):
            assert sum((w[e0] for e0 in matching),F(0))<=4*B, (name,'matching',matching)
    used=set(); matching=[]; c=[F(0)]*n
    for (i,j),wij in sorted(w.items(),key=lambda x:(-x[1],x[0])):
        if wij and i not in used and j not in used:
            matching.append((i,j)); used|={i,j}; c[i]=wij; c[j]=wij
    assert sum(c,F(0))<=8*B
    owners={}
    for (i,j),wij in w.items():
        k=i if c[i]>=wij else j
        assert c[k]>=wij
        owners[i,j]=k
    N={i:[] for i in range(n)}
    for (i,j),k in owners.items(): N[k].append(j if k==i else i)
    a={i:SQ(ai2[i]) for i in range(n)}
    s={}; z={}; fourth={}; u={}
    for i in range(n):
        neighbors=N[i]
        mom2=F(0); mom4=F(0); l1=Decimal(0)
        for yy in product(*[supports[j] for j in neighbors]):
            p=F(1)
            for j,b in zip(neighbors,yy):p*=laws[j][b]
            sq=sum((laws[i][aa]*(sum((h2[min(i,j),max(i,j),aa,b] if i<j else h2[min(i,j),max(i,j),b,aa] for j,b in zip(neighbors,yy)),F(0)))**2 for aa in supports[i]),F(0))
            mom2+=p*sq;mom4+=p*sq**2;l1+=D(p)*SQ(sq)
        s[i]=mom2;z[i]=l1;fourth[i]=mom4
        assert s[i]==sum((e[min(i,j),max(i,j)] for j in N[i]),F(0))
        assert s[i]<=I[i]
        assert fourth[i]<=3*s[i]**2+c[i]**2*s[i],(name,'fourth')
        assert D(s[i])<=z[i]*(D(c[i])+(3*D(M)).sqrt())+TOL,(name,'moment interp',i)
        acc=Decimal(0)
        for other in product(*[supports[j] for j in range(n) if j!=i]):
            x0=list(other)
            p=F(1)
            for j,b in zip((j for j in range(n) if j!=i),other):p*=laws[j][b]
            vals=[]
            for aa in supports[i]:
                x=tuple(other[:i])+(aa,)+tuple(other[i:])
                vals.append((laws[i][aa],f[x]))
            avg=sum((p1*v for p1,v in vals),F(0))
            vv=sum((p1*(v-avg)**2 for p1,v in vals),F(0))
            acc+=D(p)*SQ(vv)
        u[i]=acc
        assert a[i]<=u[i]+TOL
        assert z[i]<=u[i]+a[i]+TOL,(name,'projection',i,z[i],u[i],a[i])
        assert z[i]<=SQ(M)+TOL
    assert sum(u.values(),Decimal(0))<=8*D(B)+TOL,(name,'section')
    assert sum(z.values(),Decimal(0))<=16*D(B)+TOL,(name,'owned first')
    assert sum(s.values(),F(0))==sum(e.values(),F(0))
    coef=16*(Decimal(1)+Decimal(3).sqrt())
    assert D(var)<=coef*D(B)*SQ(M)+TOL, (name,'terminal',var,B,M)
    return {'case':name,'coords':n,'support_sizes':list(map(len,supports)),
            'B':str(B),'V':str(var),'M':str(M),
            'matching':str(matching),'sum_owner_cost':str(sum(c,F(0))),
            'sum_sections':str(sum(u.values(),Decimal(0))),
            'sum_owned_first':str(sum(z.values(),Decimal(0))),
            'ratio_V2_B2M':str(var**2/(B**2*M)) if B and M else '0'}


def generate():
    yield 'constant_empty', [], lambda x:F(7,3)
    yield 'single_skew', [[F(999,1000),F(1,1000),F(0)]],lambda x:[F(2),F(-3),F(8)][x[0]]
    yield 'heterogeneous_zeros', [[F(1,2),F(1,2)], [F(1,3),F(2,3),F(0)], [F(1,4),F(1,4),F(1,2),F(0)], [F(1,2),F(1,2)]], lambda x: F(2*x[0]*x[1]-3*x[2]*x[3]+x[0]-x[1],7)
    for n in (2,4,6):
        laws=[[F(1,2)]*2 for _ in range(n)]+[[F(1,n)]*n]
        yield 'categorical_star_'+str(n),laws,lambda x,n=n: F(2*x[x[-1]]-1)-sum((F(2*x[i]-1) for i in range(n)),F(0))/n
    random.seed(20261114)
    for k in range(24):
        n=random.randint(2,5)
        laws=[]
        for i in range(n):
            count=random.randint(2,4)
            vec=[random.randint(0,6) for _ in range(count)]
            if not sum(vec):vec[0]=1
            total=sum(vec)
            laws.append([F(v,total) for v in vec])
        singleton={i:[F(random.randint(-6,6),5) for a in q] for i,q in enumerate(laws)}
        pair={(i,j):[[F(random.randint(-5,5),7) for b in laws[j]] for a in laws[i]] for i,j in combinations(range(n),2)}
        def f(x,sg=singleton,p=pair):
            return F(3,7)+sum((sg[i][x[i]] for i in range(len(x))),F(0))+sum((v[x[i]][x[j]] for (i,j),v in p.items()),F(0))
        yield 'random_'+str(k),laws,f

if __name__=='__main__':
    results=[check(*case) for case in generate()]
    print(json.dumps({'checker':'source-compatible-ownership-factorization-v1','cases_passed':len(results),'results':results},indent=2))
