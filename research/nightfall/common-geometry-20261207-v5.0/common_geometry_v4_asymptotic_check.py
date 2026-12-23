"""Exact author-side controls, independent child-first enumeration, h=-x^-7 on nonzero labels."""
from itertools import permutations
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

def cyc(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i in seen: continue
        c=[];j=i
        while j not in seen:
            seen.add(j);c.append(j);j=p[j]
        out.append(tuple(c))
    return out

def inspect(r,a):
    v=cyc(r);fs=cyc(tuple(r[a[i]] for i in range(len(r))))
    at={i:k for k,c in enumerate(fs) for i in c};vt={i:k for k,c in enumerate(v) for i in c}
    e=[(i,j) for i,j in enumerate(a) if i<j]
    adj=[[] for _ in v]
    for i,j in e:adj[vt[i]].append((vt[j],i));adj[vt[j]].append((vt[i],i))
    def reach(skip=-1):
        seen={0};todo=[0]
        for k in todo:
            for q,i in adj[k]:
                if i!=skip and q not in seen:seen.add(q);todo.append(q)
        return len(seen)==len(v)
    if min(map(len,v))<3 or len(v)-len(e)+len(fs)!=2 or not reach() or any(not reach(i) for i,j in e):return None
    return v,fs,at,e

def canonical(r,a,root):
    order=[root];ix={root:0}
    for i in order:
        for j in (r[i],a[i]):
            if j not in ix:ix[j]=len(order);order.append(j)
    return tuple(ix[r[i]] for i in order),tuple(ix[a[i]] for i in order)

def parts(D,b):
    v,fs,at,e=D
    return [c for c in v if all(at[i]!=b for i in c)],[c for c in e if all(at[i]!=b for i in c)]

@lru_cache(None)
def H(p,xs):
    out=[F(1)]+[F(0)]*p
    for x in xs:
        for k in range(1,p+1):out[k]+=x*out[k-1]
    return out[p]

def weight(D,b,vals,x,leading):
    v,fs,at,e=D
    def W(c):
        z=tuple(F(1)/vals[at[i]] for i in c)
        if leading and any(at[i]==b for i in c):z=(F(1)/x,)*sum(at[i]==b for i in c)
        return H(6,tuple(sorted(z)))
    z=F((-1)**(len(e)+1))/x
    for c in v:z*=W(c)
    for c in e:z/=W(c)
    return z

# Exact rational-filter control at r=3,s=1 using reciprocal divided differences,
# rather than the pure inverse-power test above. Confluent evaluations use a
# truncated Taylor series of z^(m+5)/(1+z^2)^4.
from math import comb
@lru_cache(None)
def rational_W(xs):
    xs=tuple(sorted(xs));m=len(xs);zs=tuple(sorted(1/x for x in xs))
    @lru_cache(None)
    def dd(z):
        n=len(z)-1
        if z[0]!=z[-1]:return (dd(z[1:])-dd(z[:-1]))/(z[-1]-z[0])
        a=z[0]
        # Taylor coefficients of denominator (1+(a+t)^2)^4, then exact series division.
        den=[F(1)]+[F(0)]*n
        for _ in range(4):
            den=[sum(den[k-j]*c for j,c in enumerate((1+a*a,2*a,F(1))) if j<=k) for k in range(n+1)]
        num=[6*comb(m+5,k)*a**(m+5-k) if k<=m+5 else F(0) for k in range(n+1)]
        res=[]
        for k in range(n+1):res.append((num[k]-sum(den[j]*res[k-j] for j in range(1,k+1)))/den[0])
        return res[-1]
    return dd(zs)

def rational_summed(maps,x,ys):
    total=F(0)
    for r,a in maps:
        D=inspect(r,a);v,fs,at,e=D;b=at[0];run=[j for j in range(3) if j!=b]
        for t in (ys,ys[::-1],tuple(-z for z in ys),tuple(-z for z in ys[::-1])):
            vals={b:x,run[0]:t[0],run[1]:t[1]}
            def W(c):return rational_W(tuple(sorted(vals[at[i]] for i in c)))
            z=F((-1)**(len(e)+1))/x
            for c in v:z*=W(c)
            for c in e:z/=W(c)
            total+=z/4
    return total

def main():
    maps=set();counts=Counter()
    for E in (2,3,4):
        a=tuple([i^1 for i in range(2*E)]+[2*E]);n=len(a)
        for r in permutations(range(n)):
            v=cyc(r)
            if len(v)!=E-1 or min(map(len,v))<3:continue
            D=inspect(r,a)
            if D is None:continue
            b=D[2][2*E];vi,ei=parts(D,b)
            if len(ei)-len(vi)!=1:continue
            maps.add(canonical(r,a,2*E))
    for r,a in maps:counts[len(a)//2]+=1
    print('L=2 rooted maximal proper one-point maps by E:',dict(sorted(counts.items())),flush=True)
    x=F(2);tests=0
    def summed(ys,lead):
        z=F(0)
        for r,a in maps:
            D=inspect(r,a);b=D[2][0];run=[j for j in range(3) if j!=b]
            for t in (ys,ys[::-1]):z+=weight(D,b,{b:x,run[0]:t[0],run[1]:t[1]},x,lead)/2
        return z
    for ys in ((F(3),F(5)),(F(-3),F(5)),(F(-4),F(-7)),(F(7,3),F(-8,5)),(F(5),F(5))):
        assert summed(ys,True)==0;tests+=2*len(maps)
    print('Exact leading summands checked:',tests,'all five symmetrized sums zero',flush=True)
    vc=Counter()
    for E in (2,3):
        a=tuple(i^1 for i in range(2*E))
        for r in permutations(range(2*E)):
            if len(cyc(r))!=E-1:continue
            D=inspect(r,a)
            if D is None:continue
            for b in range(3):
                vi,ei=parts(D,b)
                if len(ei)-len(vi)!=1:continue
                v,fs,at,e=D
                inc=[sum(at[i]==j for c in v if any(at[k]==b for k in c) for i in c)-sum(at[i]==j for c in e if any(at[k]==b for k in c) for i in c) for j in range(3) if j!=b]
                assert inc==[1,1] and len(ei)==1 and not vi
                vc[E]+=1
    weights={E:F(v,2**E*factorial(E)) for E,v in vc.items()}
    assert weights=={2:F(1),3:F(1,2)}
    print('Vacuum labelled counts:',dict(vc),'symmetry-weighted counts:',weights,flush=True)
    a0,b0=F(3),F(5)
    def avg(T):return (summed((T*a0,T*b0),False)+summed((-T*a0,-T*b0),False))/(2*T**4)
    aa,bb=1/a0,1/b0;target=x*(aa*aa+aa*bb+bb*bb)/H(6,tuple(sorted((aa,bb))))
    errs=[abs(avg(F(t))-target) for t in (8,16,32,64)]
    print('Second-order exact target:',target,'relative errors:',[float(z/abs(target)) for z in errs],flush=True)
    assert all(b<a for a,b in zip(errs,errs[1:])) and errs[-1]/abs(target)<F(1,100)
    target_r=target/6
    errs_r=[abs(rational_summed(maps,x,(F(t)*a0,F(t)*b0))/F(t)**4-target_r) for t in (8,16,32,64)]
    print('Rational-filter r=3,s=1 second-order target:',target_r,'relative errors:',[float(z/abs(target_r)) for z in errs_r],flush=True)
    assert all(b<a for a,b in zip(errs_r,errs_r[1:])) and errs_r[-1]/abs(target_r)<F(1,100)
    U=[(F(2),F(18,19)),(F(3),F(12,19))];kap=F(20,19);flux=F(1,2);P=F(36,19);C=[]
    for u,v in U:
        lam=(u+v)/2;assert u*v==P and u==lam+kap*flux**2*u*u/2 and v==lam-kap*flux**2*u*u/2
        C.append(4*flux**2*u*u/(3*P));assert v>=F(12,19)
    assert C==[F(19,27),F(19,12)] and C[1]-C[0]==F(95,108)
    assert F(18,19)*3**2==3*1*(1+1)+F(12,19)*2**2==F(162,19)
    assert 2*2*(2+1)+F(18,19)*2**2==F(12,19)*5**2==F(300,19)
    print('Regular electrovacuum pair: exact Einstein equations, common volume/flux, charge gap 95/108, two common external squared labels.',flush=True)
if __name__=='__main__':main()
