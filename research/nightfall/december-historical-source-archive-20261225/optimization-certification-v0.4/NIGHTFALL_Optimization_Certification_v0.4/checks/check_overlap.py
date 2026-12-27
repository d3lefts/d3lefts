"""Two calculations of the quota obstruction. Run with python3 -I check_overlap.py.
The Taylor complex uses unexpanded edges. The second computation constructs
all induced subcomplexes of the coordinate support complex up to permutations
inside each block. The finite decision recurrence comes from check_profiles.
"""
from fractions import Fraction as Q
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import runpy

optimize=runpy.run_path(str(Path(__file__).with_name('check_profiles.py')))['optimize']

def bits(b):
    while b:
        i=b&-b
        yield i
        b-=i

def rank2(columns):
    basis={}
    for c in columns:
        while c:
            j=c.bit_length()
            if j not in basis:
                basis[j]=c
                break
            c^=basis[j]
    return len(basis)

def rank(columns,p=2):
    if p==2:
        return rank2(sum(1<<i for i in c if c[i]%2) for c in columns)
    pivots={}
    for c in columns:
        c={i:(a%p if p else Q(a)) for i,a in c.items() if a}
        while c:
            k=max(c)
            v=c[k]
            if k not in pivots:
                d=pow(v,-1,p) if p else 1/v
                pivots[k]={i:((a*d)%p if p else a*d) for i,a in c.items()}
                break
            for i,a in pivots[k].items():
                val=c.get(i,0)-a*v
                if p: val%=p
                if val: c[i]=val
                else: c.pop(i,None)
    return len(pivots)

def taylor(H,p=2):
    # Taylor strand after tensoring the ideal resolution with its residue field.
    # Differential entries survive precisely when the lcm did not change.
    groups=defaultdict(list)
    union={0:0}
    for sub in range(1,1<<len(H)):
        a=sub&-sub
        U=union[sub]=union[sub^a] | H[a.bit_length()-1]
        groups[U,sub.bit_count()-1].append(sub)
    bd={}
    for key,faces in groups.items():
        U,h=key
        rows={f:i for i,f in enumerate(groups.get((U,h-1),()))}
        cols=({rows[f^i]:(-1)**j for j,i in enumerate(bits(f)) if f^i in rows}
              for f in faces)
        bd[key]=rank(cols,p)
    result={}
    for (U,h),faces in groups.items():
        b=len(faces)-bd[U,h]-bd.get((U,h+1),0)
        assert b>=0
        if b:result[U,h]=b
    return result

def weighted(betti,t):
    return max(sum(tv for v,tv in enumerate(t) if S>>v&1)-i for (S,i) in betti)

def families(n):
    def visit(chosen,start):
        if chosen: yield chosen
        for edge in range(start,1<<n):
            if not any(e&edge==e for e in chosen):
                yield from visit(chosen+(edge,),edge+1)
    yield from visit((),1)

def support_complex(n,H):
    return [b for b in range(1<<n) if all(b&e!=e for e in H)]

def topcycle(n,H):
    # Reduced top homology over F2 includes the augmented boundary in degree zero.
    faces=support_complex(n,H)
    a=max(x.bit_count() for x in faces)
    largest=[x for x in faces if x.bit_count()==a]
    rk=rank2(sum(1<<(x^i) for i in bits(x)) for x in largest)
    return a,len(largest)>rk

@lru_cache(None)
def homology(allowed):
    faces=defaultdict(list)
    for f in allowed: faces[f.bit_count()].append(f)
    bd={}
    for sz,F in faces.items():
        bd[sz]=rank2(sum(1<<(f^j) for j in bits(f)) for f in F)
    return [s-1 for s,F in faces.items() if len(F)>bd[s]+bd.get(s+1,0)]

def masks(sizes):
    return [((1<<r)-1)<<sum(sizes[:j]) for j,r in enumerate(sizes)]

def induced_cd(H,r,t):
    # The restriction S may be a prefix in each block by symmetry.
    m=masks(r)
    eligible=[]
    for b in range(1<<sum(r)):
        good=sum(1<<v for v in range(len(r)) if r[v]-(b&m[v]).bit_count()>=t[v])
        if any(good&e==e for e in H): eligible.append(b)
    best=0
    for dims in product(*(range(i+1) for i in r)):
        S=sum(((1<<a)-1)<<sum(r[:v]) for v,a in enumerate(dims))
        if S.bit_count()<=best:continue
        faces=tuple(b for b in eligible if b&S==b)
        for j in homology(faces):
            best=max(best,S.bit_count()-j-1)
    return best

def tests():
    counter=Counter()
    gaps=Counter()
    for n in range(1,5):
        for H in families(n):
            counter['clutters']+=1
            betti=taylor(H)
            a,top=topcycle(n,H)
            assert top==(((1<<n)-1,n-a-1) in betti)
            if top:counter['top classes']+=1
            edges=[[q.bit_length()-1 for q in bits(e)] for e in H]
            for t in product((1,2),repeat=n):
                cost=weighted(betti,t)
                upper=sum(t)-n+a+1
                assert cost<=upper and (not top or cost==upper)
                # Inflate each block to size 2 with independent quotas t_v.
                cd=induced_cd(H,(2,)*n,t)
                assert cd==cost,(H,t,cost,cd)
                counter['quota comparisons']+=1
                # Check exact optimization once at u=0, then at u=1 on positive tolerances.
                for u in range(2):
                    r=tuple(i+u for i in t)
                    if sum(r)>8:continue
                    m=masks(r)
                    def scores(x):
                        d=[(x&mask).bit_count() for mask in m]
                        return [max(d[j] for j in edge) for edge in edges]
                    c,A,W=optimize(sum(r),0,scores,u)
                    assert c==max(sum(t[i] for i in edge) for edge in edges)
                    assert cost<=A<=upper and cost<=W<=upper,(H,t,A,W)
                    if top:
                        assert cost==A==W
                        counter['top class tree comparisons']+=1
                    counter['tree comparisons']+=1
                    gaps[A-cost,W-cost]+=1
    print('PASS',dict(counter))
    print('Coordinate gaps (A-lower,W-lower)',sorted(gaps.items()))
    facets=[sum(1<<(int(i)-1) for i in s)
            for s in "123 124 135 146 156 236 245 256 345 346".split()]
    H=tuple(63^e for e in facets)
    assert topcycle(6,H)==(3,True)
    for p in (0,2,3):
        beta=taylor(H,p)
        assert weighted(beta,(1,)*6)==(4 if p==2 else 3)
        for t in product((1,2,3),repeat=6):
            assert weighted(beta,t)==(sum(t)-2 if p==2 else sum(t)-min(t)-2)
        print('PASS field',p or 'Q','weighted projective-plane profiles',3**6,
              'top multidegrees',sorted((bin(s).count('1'),i,b) for (s,i),b in beta.items() if s==63))
    print('PASS total weighted projective-plane rows',3*3**6)
if __name__=='__main__':
    assert __debug__
    tests()
