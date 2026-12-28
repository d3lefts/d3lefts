"""Build two rational certificates for the nine-reading example."""
import json, math
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement as ms
from direct import multiply
from dual import poly, Gvalue
root=Path(__file__).resolve().parent
p=6
def system(X):
    cols=list(ms(range(9),3))
    E={}
    R={}
    for k,M in enumerate(cols):
        for s in range(6):
            for j in range(9):
                for mon,c in multiply((X[i]**s,int(i==j)) for i in M).items():
                    if c:E.setdefault((s,j,sum(mon)),{})[k]=c
        for mon,c in multiply([X[i]**s for s in range(6)]for i in M).items():
            if c:R.setdefault(mon,{})[k]=c
    return sorted(E.items()),sorted(R.items())
def solve(rows,rhs):
    basis={}
    for equation,value in zip(rows,rhs,strict=True):
        w={i:Q(v)for i,v in equation.items()if v}
        z=Q(value)
        while w:
            j=min(w)
            if j not in basis:
                v=w[j];basis[j]=({i:a/v for i,a in w.items()},z/v)
                break
            a,b=basis[j];f=w[j];z-=b*f
            for k,v in a.items():
                c=w.get(k,0)-v*f
                if c:w[k]=c
                else:w.pop(k,None)
        else:assert z==0
    out={}
    for i in sorted(basis,reverse=True):
        a,b=basis[i]
        out[i]=b-sum(v*out.get(k,0)for k,v in a.items())
    assert all(sum(out.get(i,0)*v for i,v in row.items())==z for row,z in zip(rows,rhs,strict=True))
    return {i:v for i,v in out.items()if v}
def encode(keys,x):
    return [[*keys[i],v.numerator,v.denominator]for i,v in x.items()if v]
def main():
    X=list(range(-4,5));Y=X[:-1]+[5]
    cols=list(ms(range(9),3))
    E,R=system(Y)
    f=solve([r for t,r in E+R],[0]*len(E)+[int(t==(1,3,4))for t,r in R])
    E,R=system(X)
    g=poly(X)
    rel={m:Q(Gvalue(g,[1],*t))for m,(t,r) in enumerate(R)if len(set(t))==3}
    assert rel[[m for m,r in R].index((1,3,4))]==1152
    rows=[{i:r[j] for i,(t,r) in enumerate(E)if j in r}for j in range(len(cols))]
    z=[sum(v*R[m][1].get(j,0)for m,v in rel.items()) for j in range(len(cols))]
    w=solve(rows,z)
    obj=dict(original=X,replaced=Y,clean_obstruction=encode([t for t,r in R],rel),
        plane_combination=encode([t for t,r in E],w),lift=encode(cols,f))
    (root/'witness.json').write_text(json.dumps(obj,indent=1)+'\n')
    print('Nonzero terms in obstruction, plane combination, lift:',*(len(obj[k]) for k in ('clean_obstruction','plane_combination','lift')))
    print('Cubic lift common denominator:',math.lcm(*(v.denominator for v in f.values())))
if __name__=='__main__':main()
