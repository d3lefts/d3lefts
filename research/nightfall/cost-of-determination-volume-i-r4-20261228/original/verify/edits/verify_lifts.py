"""Integer identities in independent coefficients c1,...,cn.
No discovery code, modular ranks, floating point or external packages.
A term of c_j has weight j where g(z)=z^n+c1 z^(n-1)+...+cn.
Six bits per exponent. No product here has ordinary degree as high as 64.
"""
from collections import defaultdict, Counter
from itertools import combinations, combinations_with_replacement as multisets, permutations, product
from functools import lru_cache
from math import prod
from pathlib import Path
LIFTS=Path(__file__).resolve().parent/'lifts'

def c(j):
    assert 0<=j<=10
    return 0 if j==0 else 1 << (6*(j-1))

def read(name):
    a=defaultdict(dict)
    n=10 if name=='0123' else 7
    for line in (LIFTS/(name+'.txt')).read_text().splitlines():
        inds,m,value=line.split()
        I=tuple(map(int,inds))
        assert list(I)==sorted(I) and len(I)==len(name) and max(I)<n
        factors=tuple(int(x,16) for x in m) if m!='-' else ()
        assert all(0<j<=n for j in factors)
        assert sum(factors)==sum(I)-sum(map(int,name))-(6 if n==10 else 0)
        assert len(factors)<=30 and int(value)
        mon=sum(map(c,factors))
        assert mon not in a[I]
        a[I][mon]=int(value)
    return dict(a)

def add(A,F,offset=0,scalar=1):
    for mon,val in F.items():
        k=mon+offset
        t=A.get(k,0)+val*scalar
        if t:A[k]=t
        elif k in A:del A[k]

def perm_sign(t):
    return (-1)**sum(a>b for a,b in combinations(t,2))

@lru_cache(None)
def reduced_power(n,e):
    # Coefficients of T^e in the quotient by one monic polynomial.
    if e<n:return {(e,0):1}
    h=Counter()
    for j in range(1,n+1):
        for (k,m),x in reduced_power(n,e-j).items():h[k,m+c(j)]-=x
    return {z:v for z,v in h.items() if v}

def check_four(a):
    # Define the tensor by multiplying an alternating form by the
    # Vandermonde on its four point arguments. Expand all 24 terms.
    @lru_cache(None)
    def omega(I):
        if len(set(I))<4:return {}
        S=tuple(sorted(I))
        return {k:perm_sign(I)*x for k,x in a.get(S,{}).items()}
    assert all(len(set(I))==4 for I in a)
    def B(I):
        r={}
        for pi in permutations(range(4)):
            sign=perm_sign(pi)
            for terms in product(*(reduced_power(10,i+j).items() for i,j in zip(I,pi))):
                K=tuple(k for (k,m),v in terms)
                add(r,omega(K),sum(m for (k,m),v in terms),sign*prod(v for z,v in terms))
        return r
    assert B((0,1,2,3))=={0:1}
    for s in range(4):
        for i,j in multisets(range(10),2):
            assert not B((s,s,i,j)),(s,i,j)
    return 220

@lru_cache(None)
def product_on_fault(I):
    # Multiply [Z^i] (g(Z)-g(T))/(Z-T) for i in I, then take the remainder.
    raw={(0,0):1}
    for i in I:
        vals=Counter()
        for (e,m),v in raw.items():
            for j in range(7-i):vals[e+j,m+c(6-i-j)]+=v
        raw=vals
    out=Counter()
    for (e,m),v in raw.items():
        for (b,h),u in reduced_power(7,e).items():out[b,h+m]+=v*u
    return tuple((b,m,x) for (b,m),x in out.items() if x)

def check_three(name,a):
    d=len(name); target=tuple(map(int,name))
    assert d in (5,6) and len(a)>0
    clean={I:v for I,v in a.items() if max(I)<3}
    assert set(clean)=={target} and set(clean[target])=={0} and clean[target][0]
    assert all(all(I.count(s)<=d-3 for s in range(3)) for I in a)
    # Direct expansion of a fault twice, three times, or two faults twice each.
    repeated={}
    for b in (2,3):
        repeated[b]=[(I,len(set(permutations(I))),product_on_fault(I))
                     for I in multisets(range(7),b)]
    def contract(fixed,b):
        ans=[{} for _ in range(7)]
        for J,w,terms in repeated[b]:
            v=a.get(tuple(sorted(fixed+J)))
            if v:
                for i,m,x in terms:add(ans[i],v,m,w*x)
        return ans
    for R in multisets(range(7),d-3):
        assert not any(contract(R,3)),('triple',R)
    for s in range(3):
        for k in range(7):
            assert not any(contract((s,)*(d-3)+(k,),2)),('one double',s,k)
        result=[[{} for _ in range(7)] for _ in range(7)]
        for K,w,terms in repeated[2]:
            u=contract((s,)*(d-4)+K,2)
            for j,m,x in terms:
                for i,v in enumerate(u):
                    if v:add(result[i][j],v,m,w*x)
        assert all(not any(row) for row in result),('two doubles',s)
    return clean[target][0]

if __name__=='__main__':
    print('0123, dual power-basis repeated-axis checks',check_four(read('0123')))
    for name in ('00112','00122','01122','111222','000222'):
        t=read(name)
        print(name,'entries',len(t),'terms',sum(map(len,t.values())),'tensor value',check_three(name,t),flush=True)
    b=read('0123')
    b[(0,2,4,6)][0]+=1
    try:check_four(b)
    except AssertionError:print('PASS changed clean coefficient rejected')
    else:raise RuntimeError('missing negative control')
    a=read('00112')
    a[(0,0,1,2,6)]={c(5):1}
    try:check_three('00112',a)
    except AssertionError:print('PASS changed tail coefficient rejected')
    else:raise RuntimeError('missing negative control')
