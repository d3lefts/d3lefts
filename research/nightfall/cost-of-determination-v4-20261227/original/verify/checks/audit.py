"""2026 comparison checks. Python 3.10+ standard library. All calculations exact."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, isqrt

def need(x):
    if not x:
        raise ArithmeticError("failed check")

def arithmetic():
    D = (-1,0,1)
    grid = list(product(D,repeat=2))
    bad = {(Q(x1-x2,y2-y1)) for (x1,y1),(x2,y2) in combinations(grid,2) if y1 != y2}
    need(bad == {0,1,-1,2,-2,Q(1,2),Q(-1,2)})
    print("Rational linear grid exceptions", " ".join(map(str,sorted(bad))))
    def g(x,y): return 2*x + (y-x)*(x*y-1)
    vals=[g(x,y) for x,y in grid]
    need(len(set(vals))==9)
    print("Cubic on the nine points", vals)
    # G(x,y)=3x-y+xy^2-x^2y. Laurent exponents after (x,y)=(t,t^a).
    for a in (1,-1):
        terms={}
        for i,c in [(1,3),(a,-1),(1+2*a,1),(2+a,-1)]:
            terms[i]=terms.get(i,0)+c
        need({k:v for k,v in terms.items() if v} == {1:2})
    print("Laurent identities G(t,t) = G(t,t^-1) = 2t confirmed identically")

def split(row):
    # Exact 1/2 subdivision via de Casteljau. Each child has common factor 16.
    left=[]; right=[]
    for j in range(5):
        left.append(row[0]<<(4-j))
        right.append(row[-1]<<(4-j))
        row=[a+b for a,b in zip(row,row[1:])]
    return [left,right[::-1]]

def influence():
    # beta=b/d. Clear d^2 from 3 minus Reader p.607 formula (5), left side.
    b,d=11901,50000
    c=[[0]*5 for i in range(5)]
    c[0][0]=3*b*b
    for i,j,a in [(0,0,3*b*b),(4,0,-2*b*b),(1,1,4*b*d),(3,1,-4*b*d),
                  (0,2,d*d),(2,2,-d*d)]:
        for t,h in enumerate([-1,2,-1]):
            c[i][j+t]+=a*h
    # on the full square convert power to tensor Bernstein degree (4,4) once
    def M(i,k): return comb(i,k)*(12//comb(4,k))
    B=[[sum(c[k][l]*M(i,k)*M(j,l) for k,l in product(range(5),repeat=2))
       for j in range(5)] for i in range(5)]
    stack=[(0,B)]; leaves=0; positive=0; area=Q()
    while stack:
        dep,A=stack.pop()
        need(dep<=20)
        if min(map(min,A))>=0:
            leaves+=1
            positive+=sum(x>0 for row in A for x in row)
            area+=Q(1,4**dep)
        else:
            for strip in zip(*(split(r) for r in A)):
                for quad in zip(*(split(col) for col in zip(*strip))):
                    stack.append((dep+1,list(zip(*quad))))
    need(area==1)
    # Verified upper enclosure for the explicit constant.
    U=lambda r: Q(isqrt(r*10**24)+1,10**12)
    C=(2*(1+U(2))*U(3)+Q(11901,6250))**2
    need(C<Q(10542,100))
    print("Influence interpolation",leaves,"boxes",25*leaves,"coefficients",positive,
          "positive; cover area",area,"; C2 < 105.42")
    # For f=(sum of n independent fair signs)/n, V=1/n, Inf_i=1/n^2.
    for n in range(1,10):
        vals=[sum(q) for q in product((-1,1),repeat=n)]
        variance=Q(sum(x*x for x in vals),len(vals)*n*n)
        influence=Q(sum((x-y)**2 for x,y in zip(vals[::2],vals[1::2])),2*len(vals)*n*n)
        need(variance**2==influence==Q(1,n*n))
    print("Mean of fair signs: variance squared = max influence, n=1..9")

def prices(q,n,m):
    # Direct enumeration of purchases and proofs. For each demand t, a proof
    # rules out ALL purchases of size C_t-1. Test each proper subfamily size
    # by a mask covering exactly that collection of purchases.
    N=q+n; core=(1<<q)-1; universe=(1<<N)-1
    rows=[core | 1<<(q+i) for i in range(m)]
    rows+=[universe ^ 1 ^ sum(1<<(i+q) for i in W) for W in combinations(range(n),m-2)]
    def fail(x,t):
        return sum(1<<i for i,r in enumerate(rows) if (r&x).bit_count()<t)
    obs=[]
    for t in [q,q+1]:
        c=min(x.bit_count() for x in range(1<<N) if not fail(x,t))
        fam={fail(x,t) for x in range(1<<N) if x.bit_count()==c-1}
        # Enumerate all subfamilies in increasing cardinality.
        def find():
            for h in range(1,len(rows)+1):
                for W in combinations(range(len(rows)),h):
                    mask=sum(1<<i for i in W)
                    if all(mask & b for b in fam): return h
        obs.append((c,find()))
    print("Catalogue (q,n,m)",(q,n,m),"prices and shortest witness counts",obs)
    need(obs==[(q+m-1,m+comb(n,m-2)),(q+m,m-1)])

if __name__=="__main__":
    arithmetic()
    influence()
    for q in (1,2,3):
        for m,n in ((3,4),(3,5),(4,6)): prices(q,n,m)

