"""Independent sign-basis verification of Study 00, revision 2. Python >= 3.10."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Assertions required")

def mask(cells):
    return sum(1 << (3*i+j) for i,j in cells)

rows = range(3)
rect = [mask(product(a,b)) for a in combinations(rows,2) for b in combinations(rows,2)]
six = [511 ^ mask(enumerate(p)) for p in permutations(rows)]
C = {0,*rect,*six}
assert len(C)==16 and all((x^y) in C for x in C for y in C)
assert min(x.bit_count() for x in C-{0}) == 4
def value(s,words):
    return sum(1-2*((s&b).bit_count()%2) for b in words)
signs = range(512)
r = [value(s,rect) for s in signs]
v = [value(s,six) for s in signs]
assert Counter(zip(r,v)) == {(9,6):32,(1,-2):288,(-3,2):192}
assert all((3*y-1-x)**2 == 64 for x,y in zip(r,v))
# The explicit lottery uses 288 equally probable tickets on each side.
minus = [int(x==1) for x in r]
plus = [3*int(x==9)+int(x==-3) for x in r]
for p,expect in [(minus,F(-1,3)),(plus,F(5,9))]:
    assert sum(p)==288 and min(p)>=0
    assert sum(p[s]*r[s] for s in signs)==288
    assert F(sum(p[s]*v[s] for s in signs),288*6)==expect
    assert all(F(p[s],288) == (1+F(r[s],9)+expect*v[s])/512 for s in signs)
assert (sum(map(bool,minus)),sum(map(bool,plus))) == (288,224)
assert sum(abs(x-y) for x,y in zip(plus,minus))==576
print('PASS two sign lotteries, 288 vs 224 strings, TV 1, gap 8/9 and squared residual 16/81')
def bins(vector,S):
    totals=Counter()
    for s,x in enumerate(vector):
        totals[s&S]+=x
    return totals

# Tabulate the integer coefficients of each local histogram. No character
# diagonalization, tensor products, floating point arithmetic or LP software.
hist = []
same = []
for S in signs:
    equal = bins(minus,S)==bins(plus,S)
    assert equal == (not any(b&S==b for b in six))
    if equal:
        same.append(S)
    R,V=bins(r,S),bins(v,S)
    assert R.keys()==V.keys() and len(R)==1<<S.bit_count()
    coeff=Counter((R[s],V[s]) for s in R)
    hist.append((S.bit_count(),coeff))
assert [sum(S.bit_count()==k for S in same) for k in range(10)]==[1,9,36,84,126,126,78,18,0,0]
assert sum(S.bit_count()<=5 for S in same)==382 and len(same)==478
strips=[mask(product(a,rows)) for a in combinations(rows,2)]
assert set(strips)<=set(same)
for s in signs:
    events=sum(all((s&b).bit_count()%2==0 for b in rect if (b&S)==b) for S in strips)
    assert 4*events==3+r[s]
print("PASS three row strips, projector identity on all 512 outcomes")
print('PASS all 512 subset laws including 381 nonempty through five and the empty subset')
print('Equal laws by size 0 through 9:', [sum(S.bit_count()==i for S in same) for i in range(10)])
bad=plus.copy()
bad[0]-=1
bad[1]+=1
assert sum(bad)==288 and min(bad)>=0 and bins(bad,1)!=bins(minus,1)
print('PASS moved-ticket negative control detected on one site')

def compare(d,straight):
    h=2*d/3 if straight else max(F(0),2*d-F(16,9))
    assert all(F(minus[s],288)+(h*r[s]+d*v[s])/512>=0 for s in signs)
    # Total variation of the actual histogram on every S. Only k=9
    # uses the straight path. For k<9 use the broken path.
    maxima=[F(0)]*10
    region_tv=[]
    for k,coeff in hist:
        tv=sum(count*abs(h*x+d*y) for (x,y),count in coeff.items())/1024
        region_tv.append(tv)
        maxima[k]=max(maxima[k],tv)
    assert max(region_tv[S] for S in same)==3*h/4
    assert all(region_tv[S]==3*h/4 for S in strips)
    for i in range(1,10):
        maxima[i]=max(maxima[i],maxima[i-1])
    if straight:
        assert maxima[9]==3*d/4
    else:
        assert maxima[:9]==[0,0,0,0,h/2,h/2,d/2,
                            max(d/2,5*d/4-F(8,9)),max(d/2,d-F(4,9))]
# On each indicated interval h and the claimed maximum are affine.
# The actual maximum is convex (maximum of sums of absolute affine forms).
# Agreement with the chord at endpoints and the midpoint forces equality
# throughout. This checks the extremal paths, not optimality by itself.
for straight,breaks in [(False,[F(0),F(8,9),F(32,27),F(4,3)]),(True,[F(0),F(4,3)])]:
    for l,u in zip(breaks,breaks[1:]):
        for d in (l,(l+u)/2,u):
            compare(d,straight)
        print('PASS distance chord', 'straight' if straight else 'broken', l, u)
# All nonempty computational support boxes. A 2 denotes a free bit.
def boxes(n):
    for b in product((0,1,2),repeat=n):
        base=sum(1<<i for i,x in enumerate(b) if x==1)
        free=sum(1<<i for i,x in enumerate(b) if x==2)
        yield base,free
def contained(base,free,code):
    sub=free
    while True:
        if (base|sub) not in code:
            return False
        if not sub:
            return True
        sub=(sub-1)&free
inside=[(b,f) for b,f in boxes(9) if contained(b,f,C)]
assert len(inside)==16 and all(f==0 and b in C for b,f in inside)
print('PASS all 19683 nine-site boxes, 16 contained and every one a singleton')
# Controls for codes with genuine free bits. Generate all subspaces
# in four bits by closing under addition of one extra basis vector.
codes={frozenset([0])}
for bitstring in range(1,16):
    codes.update([c.union(x^bitstring for x in c) for c in codes])
assert len(codes)==67
for c in codes:
    I=sum(1<<i for i in range(4) if 1<<i in c)
    for b,f in boxes(4):
        assert contained(b,f,c)==(b in c and not (f&~I))
print('PASS all 67 linear codes in four bits, including free coordinates')
print('PASS 3-strip and 478-region maxima agree along every distance chord')

