"""Exact plane constraints. Supply and recheck four lifts over Q."""
import itertools as it
from pathlib import Path
import json
import sympy as s
a,b,c,u,v=s.symbols('a b c u v')
def exps(n,d):
    if n==1: yield (d,);return
    for k in range(d+1):
        for rest in exps(n-1,d-k): yield (k,*rest)
def check(P,d,expect):
    Z=s.symbols('z:'+str(P))
    xyz=(a,b,c)
    polys=[s.prod(z**i for z,i in zip(Z,e)) for e in exps(P,d)]
    evals=[a+b*i+c*i*i for i in range(P)]
    A=[];R=[]
    for h in polys:
        col=[]
        for r in range(3):
            for j in range(P):
                subst={z:i**r*u+int(i==j)*v for i,z in enumerate(Z)}
                p=s.Poly(h.xreplace(subst),u,v)
                col.extend(p.nth(d-k,k) for k in range(d+1))
        A.append(col)
        p=s.Poly(h.xreplace(dict(zip(Z,evals))),*xyz)
        R.append([p.nth(*e) for e in exps(3,d)])
    A=s.Matrix(A).T;R=s.Matrix(R).T; U=A.col_join(R)
    result=(A.cols,A.rank(),U.rank())
    print('planes',P,d,*result)
    assert result==expect
    if P!=5:return []
    ans=[]
    for want in ([a*b*c] if d==3 else [a*a*b*b,a*a*c*c,b*b*c*c]):
        rhs=s.zeros(A.rows,1).col_join(s.Matrix([s.Poly(want,*xyz).nth(*e) for e in exps(3,d)]))
        coeffs,pars=U.gauss_jordan_solve(rhs)
        coeffs=coeffs.xreplace(dict.fromkeys(list(pars),0))
        F=sum(h*t for h,t in zip(polys,coeffs))
        assert not s.expand(F.subs(dict(zip(Z,evals)))-want)
        for r,j in it.product(range(3),range(P)):
            assert not s.expand(F.subs({z:i**r*u+int(i==j)*v for i,z in enumerate(Z)}))
        ans.append({'target':str(want),'lift':str(F)})
    return ans
lifts=check(4,3,(20,20,20))+check(5,3,(35,34,35))+check(5,4,(70,50,56))
f=Path(__file__).with_name('lifts.json')
import sys
if sys.argv[1:]==['--generate']:f.write_text(json.dumps(lifts,indent=2)+'\n')
else:assert json.loads(f.read_text())==lifts
print('Four exact restrictions and 60 plane substitutions')
