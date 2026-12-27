"""Independent exhaustive finite-state oracle for the exact ANOVA update code."""
from fractions import Fraction as F
from itertools import product
from random import Random
from explicit_quadratic_observer import QuadraticObserver

R=Random(20261113)


def f_value(x,unary,pair,c):
    return c+sum((unary[i][x[i]] for i in range(len(x))),F(0))+sum(
        (T[x[a]][x[b]] for (a,b),T in pair.items()),F(0))


def direct(prob,unary,pair,c,obs):
    m=len(prob)
    remaining=[i for i in range(m) if i not in obs]
    vals=[]
    for word in product(*(range(len(prob[i])) for i in remaining)):
        x=[None]*m
        for i,j in obs.items():x[i]=j
        for i,j in zip(remaining,word):x[i]=j
        w=F(1)
        for i in remaining:w*=prob[i][x[i]]
        if w:
            vals.append((tuple(x),w,f_value(x,unary,pair,c)))
    assert sum((w for x,w,f in vals),F(0))==1
    mean=sum((w*f for x,w,f in vals),F(0))
    variance=sum((w*(f-mean)**2 for x,w,f in vals),F(0))
    influences={}
    for b in remaining:
        fiber={}
        for x,w,f in vals:
            k=tuple(x[i] for i in remaining if i!=b)
            fiber.setdefault(k,[]).append((w,f))
        inf=F(0)
        for pairs in fiber.values():
            z=sum((w for w,f in pairs),F(0))
            if z:
                avg=sum((w*f for w,f in pairs),F(0))/z
                inf+=sum((w*(f-avg)**2 for w,f in pairs),F(0))
        influences[b]=inf
    return mean,variance,influences


def make_problem():
    m=R.randint(1,4)
    prob=[]
    unary=[]
    for b in range(m):
        a=R.randint(2,3)
        masses=[R.randint(0,5) for _ in range(a)]
        if not any(masses): masses[0]=1
        prob.append(tuple(F(z,sum(masses)) for z in masses))
        unary.append(tuple(F(R.randint(-7,7),R.choice((1,2,3))) for _ in range(a)))
    pair={}
    for a in range(m):
        for b in range(a+1,m):
            if R.randrange(5)==0: continue
            pair[a,b]=tuple(tuple(F(R.randint(-4,4),R.choice((1,2,3)))
                                  for _ in range(len(prob[b])))
                            for _ in range(len(prob[a])))
    c=F(R.randint(-3,3),2)
    return prob,unary,pair,c


def verify_path(prob,unary,pair,c,path):
    ob=QuadraticObserver(prob,unary,pair,c)
    obs={}
    ctr=0
    for a,val in path:
        m,v,I=direct(prob,unary,pair,c,obs)
        assert m==ob.mean and v==ob.risk(),('risk',obs,m,ob.mean,v,ob.risk())
        assert I=={b:ob.influence(b) for b in ob.active},('influences',obs,I)
        assert sum(I.values(),F(0))==ob.potential()
        # Independent total-potential tower check for every next read choice.
        for i in ob.active:
            after=F(0)
            for yi,pi in enumerate(prob[i]):
                if pi:
                    no={**obs,i:yi}
                    _,_,post=direct(prob,unary,pair,c,no)
                    after+=pi*sum(post.values(),F(0))
            assert after==ob.potential()-ob.influence(i),('drift',obs,i)
            ctr+=1
        assert a in ob.active and prob[a][val]>0
        ob.read(a,val);obs[a]=val
    m,v,I=direct(prob,unary,pair,c,obs)
    assert m==ob.mean and v==ob.risk() and I=={b:ob.influence(b) for b in ob.active}
    return ctr

counts={'models':0,'paths':0,'exact_tower_checks':0}
for test in range(240):
    prob,unary,pair,c=make_problem()
    m=len(prob)
    # enumerate all full support words on a prefix of 3 blocks if available.
    for trial in range(5):
        order=list(range(m));R.shuffle(order)
        sz=R.randint(0,m)
        path=[(b,R.choice([i for i,p in enumerate(prob[b]) if p>0])) for b in order[:sz]]
        counts['exact_tower_checks']+=verify_path(prob,unary,pair,c,path)
        counts['paths']+=1
    counts['models']+=1
print(counts)
