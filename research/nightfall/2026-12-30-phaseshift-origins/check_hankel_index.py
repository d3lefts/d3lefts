from fractions import Fraction as Q
from itertools import combinations

# Exact Gaussian-rational arithmetic: no float eigensolver or root approximations.
def Z(x=0,y=0): return (Q(x),Q(y))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cj(a): return (a[0],-a[1])
def div(a,b):
    d=b[0]*b[0]+b[1]*b[1]; assert d
    p=mul(a,cj(b)); return (p[0]/d,p[1]/d)
def pw(z,n):
    a=Z(1)
    for i in range(n): a=mul(a,z)
    return a
def pa(a,b):
    s=[Z()]*max(len(a),len(b))
    for i,x in enumerate(a): s[i]=add(s[i],x)
    for i,x in enumerate(b): s[i]=add(s[i],x)
    return s
def pm(a,b):
    s=[Z()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): s[i+j]=add(s[i+j],mul(x,y))
    return s
def ev(p,z):
    a=Z()
    for c in reversed(p): a=add(mul(a,z),c)
    return a
def lagrange(nodes,u):
    p=[Z(1)]; d=Z(1)
    for v in nodes:
        if v!=u: p=pm(p,[neg(v),Z(1)]); d=mul(d,sub(u,v))
    return [div(c,d) for c in p]
def witness(nodes,u,M):
    a=div(Z(0,1),pw(u,M)); b=cj(a)
    L=lagrange(nodes,u); C=lagrange(nodes,cj(u))
    return [Z()]*M+pa([mul(a,x) for x in L],[mul(b,x) for x in C])
real=[Z(Q(9,10)),Z(Q(3,4)),Z(Q(1,2))]
upper=[Z(Q(3,5),Q(1,5)),Z(Q(2,5),Q(1,10)),Z(Q(1,3),Q(1,7))]
nodes=real+upper+[cj(u) for u in upper]
r=Q(1,4); W=Q(3) # arbitrary unknown conjugation-symmetric tail with total absolute weight <=3
checks=0
for k in range(1,len(upper)+1):
    for S in combinations(upper,k):
        for M in range(0,101):
            ps=[witness(nodes,u,M) for u in S]
            assert all(c[1]==0 for p in ps for c in p)
            bounds=[sum((abs(c[0])*r**j for j,c in enumerate(p)),Q(0)) for p in ps]
            if W*sum((x*x for x in bounds),Q(0))<2: break
        else: raise AssertionError('did not reach certificate')
        for p,u in zip(ps,S):
            for v in nodes:
                assert ev(p,v)==(Z(0,1) if v==u else Z(0,-1) if v==cj(u) else Z())
        # Exact -2 I on isolated finite nodes; tail form norm <2 for all real coefficient vectors.
        for i,p in enumerate(ps):
            for j,q in enumerate(ps):
                bil=Z()
                for v in nodes: bil=add(bil,mul(ev(p,v),ev(q,v)))
                assert bil==Z(-2 if i==j else 0)
        checks+=1
        print(f'k={k}, degree={len(ps[0])-1}, tail-norm bound <2: exact PASS')
print(f'PASS: {checks} exact finite negative-subspace certificates, each valid for arbitrary tails satisfying the stated radius and total weight contract.')
