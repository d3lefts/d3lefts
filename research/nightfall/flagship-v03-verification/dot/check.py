"""Author-side finite combinatorial checks, not a replay of the height theorem."""
from itertools import product, combinations
from fractions import Fraction as Q
from math import comb
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

def partitions(items):
    if not items:
        yield ()
        return
    a,*tail=items
    for pp in partitions(tail):
        yield ((a,),)+pp
        for i in range(len(pp)):
            yield pp[:i]+((a,)+pp[i],)+pp[i+1:]

def signatures(m,q):
    for mask in product([0,1],repeat=m):
        ids=[i for i in range(m) if mask[i]]
        for pp in partitions(ids):
            for phases in product(range(q),repeat=len(ids)-len(pp)):
                it=iter(phases)
                yield tuple(tuple((i,0 if j==0 else next(it)) for j,i in enumerate(block)) for block in pp)

def stirling(n,k):
    if n==0:return int(k==0)
    if k<=0:return 0
    return stirling(n-1,k-1)+k*stirling(n-1,k)

def count(m,q):
    return sum(comb(m,s)*sum(stirling(s,k)*q**(s-k) for k in range(s+1)) for s in range(m+1))

def torus(rows,rhs,d,q):
    """Yield (T, constrained phase vector, rank) for M x = rhs in multiplicative notation."""
    if not rows:
        yield Matrix.eye(d),(),0
        return
    if not d:
        if all(v%q==0 for v in rhs):yield Matrix.zeros(0,0),(),0
        return
    M=Matrix(rows)
    D,S,T=(a.to_Matrix() for a in smith_normal_decomp(DomainMatrix.from_Matrix(M).convert_to(ZZ)))
    assert S*M*T==D and abs(S.det())==abs(T.det())==1
    rr=S*Matrix(rhs)
    rank=sum(D[i,i]!=0 for i in range(min(D.shape)))
    if any(rr[i]%q for i in range(rank,len(rows))):return
    choices=[[a for a in range(q) if (D[i,i]*a-rr[i])%q==0] for i in range(rank)]
    for phases in product(*choices):yield T,phases,rank

def feasible_identity_pattern(sig,q,power,coeffs):
    # b=(x,y,u,v), no monomial dependence; all abstract patterns realized
    # Raised phase sum uses Q (q=2).
    return all(sum(coeffs[i]*(-1)**(phase*power) for i,phase in block)==0 for block in sig)

def collision_from_signature(sig):
    # Use separate positive primes for each independent block.
    x=[Q(0)]*4
    for block,p in zip(sig,[2,3,5,7]):
        for i,phase in block:x[i]=Q(p)*(-1)**phase
    return tuple(x[:2])!=tuple(x[2:]),x

def monomial_witness(rows,rhs,exclude,d):
    # q=2 rational field. Constraints and exclusions have torsion constants.
    for T,phases,r in torus(rows,rhs,d,2):
        y=[Q((-1)**a) for a in phases]+[Q(p) for p in [2,3,5,7,11,13][:d-r]]
        x=[prod_pow(y,list(T.row(i))) for i in range(d)]
        assert all(prod_pow(x,row)==(-1)**a for row,a in zip(rows,rhs))
        if all(prod_pow(x,row)!=(-1)**a for row,a in exclude):return x
    return None

def prod_pow(xs,row):
    z=Q(1)
    for x,n in zip(xs,row):z*=x**int(n)
    return z

def main():
    for m in range(7):
        for q in (1,2,4):
            all_s=list(signatures(m,q))
            assert len(set(all_s))==len(all_s)==count(m,q)
    print("Signature counts: m=4, q'=1,2,4:",[count(4,q) for q in (1,2,4)])
    # For rationals, recover exact seven exceptions in a grid; explicit representative
    # suffices to test off-diagonal because free block values are distinct primes.
    for n in (1,2,3):
        bad=set()
        for k in {Q(a,b) for a in range(-8,9) for b in range(1,9)}:
            for sig in signatures(4,2):
                if feasible_identity_pattern(sig,2,n,[1,k,-1,-k]):
                    off,x=collision_from_signature(sig)
                    assert x[0]**n+k*x[1]**n==x[2]**n+k*x[3]**n
                    if off:
                        bad.add(k);break
        if n%2:assert bad=={Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)}
        else:assert len(bad)==len({Q(a,b) for a in range(-8,9) for b in range(1,9)})
        print("rational collision pattern parity",n%2,"bad coefficients tested",len(bad))
    # SNF feasibility and exclusions; compare with bounded brute-force witnesses.
    pool=[Q(-2),Q(-1),Q(1),Q(2),Q(3),Q(1,2),Q(-1,2)]
    rows_pool=[(-2,0),(-1,1),(1,1),(0,2),(2,-2),(1,0),(0,1)]
    total=0
    for rows in combinations(rows_pool,2):
        for rhs in product(range(2),repeat=2):
            for ex in [[],[((1,0),0)],[((1,-1),0),((1,-1),1)]]:
                w=monomial_witness(rows,rhs,ex,2)
                brute=any(all(prod_pow(x,row)==(-1)**a for row,a in zip(rows,rhs))
                          and all(prod_pow(x,row)!=(-1)**a for row,a in ex)
                          for x in product(pool,repeat=2))
                assert not brute or w is not None
                total+=1
    assert monomial_witness([(2,)], [1], [], 1) is None
    assert monomial_witness([(2,)], [0], [((1,),0),((1,),1)], 1) is None
    assert monomial_witness([], [], [((1,-1),0),((1,-1),1)],2)==[Q(2),Q(3)]
    print("SNF/exclusion finite controls:",total+3)
    print("PASS (finite controls only)")
if __name__=="__main__":main()
