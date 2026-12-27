"""Referee proposals. Python 3.11+, standard library, run with assertions.
The physical test uses only the two lists and the Boolean function in the article.
Each phase on label one is stored as 5 times its value, a Gaussian integer.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod, isqrt
from collections import Counter

D = [4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127]
E = [127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4]
def sign(u,t):
    a,b,c,d,e,q = ((u>>j)&1 for j in range(6))
    return (-1)**((b*q*(d^t) ^ b*(a^d)*(a^e) ^ c*q*(a^e^q) ^ a*t ^ c*q ^ q*t)&1)

def physical(cols,shared):
    n = len(cols)
    site_count = 2*n+int(shared)
    def local(x,t):
        return sum(((((t<<6)|x)&a).bit_count()&1)<<i for i,a in enumerate(cols))
    ref = 17  # full seven-bit cross shift 81
    zero,plus = {},{}
    for t,x,y in product((0,1),range(64),range(64)):
        w = local(x,t) | (local(y,t)<<n) | ((t*shared)<<(2*n))
        if not t:
            zero[w] = sign(x,0)*sign(y,0)
        else:
            A = 3*sign(x^ref,0)*sign(y^ref,0)
            H = 4*sign(x,1)*sign(y,1)
            assert A*A + H*H == 25
            plus[w] = A,H
    assert len(zero)==len(plus)==4096 and not zero.keys() & plus.keys()
    assert sum(a*h for a,h in plus.values())==0
    b = min(w.bit_count() for w in plus)
    assert b==(11 if shared else 18)
    S0 = local(ref,1) | (local(ref,1)<<n) | (shared<<(2*n))
    assert all(plus[w^S0][0]==3*z for w,z in zero.items())
    assert all((w^S0) in plus for w in zero)
    for k in (b,b+1):
        regions = {w for w in plus if w.bit_count()==k}
        if k==b+1:
            regions.update(w^(1<<i) for w in plus if w.bit_count()==b
                           for i in range(site_count) if not (w>>i)&1)
        assert len(regions)==(49 if k==b else 1302 if shared else 1386)
        attained, full_imag = 0,0
        for S in sorted(regions):
            # Match on the discarded bits and assemble the actual sparse matrix.
            Y = {w&~S:(w&S,A,-H) for w,(A,H) in plus.items()}
            assert len(Y)==4096
            matrix = {}
            for w,sg in zero.items():
                j,a,h = Y[w&~S]
                entry = matrix.setdefault((w&S,j),[0,0])
                entry[0] += sg*a
                entry[1] += sg*h
            # A partial permutation matrix has trace norm equal to the entrywise sum.
            assert len(matrix)==len({i for i,j in matrix})==len({j for i,j in matrix})
            assert all(h==0 for a,h in matrix.values())
            full_imag += len(matrix)
            tr = sum(abs(a) for a,h in matrix.values())
            assert tr<=3*4096
            attained += (tr==3*4096)
            if S&S0==S0: assert tr==3*4096
        assert attained>0
        print('PASS physical',site_count,'k',k,'regions',len(regions),'cancelled entries',
              full_imag,'maximum 3/5, ties',attained,flush=True)
    # Extend the translated region to full rank. Opposite halves have matching
    # complements, with different retained strings for all message pairs.
    allwords = list(zero)+list(plus)
    for i,j in product(range(n),repeat=2):
        T = S0|(1<<i)|(1<<(j+n))
        if len(set(w&T for w in allwords))==8192:break
    else:raise AssertionError("no injective extension")
    assert T.bit_count()==b+2
    assert Counter(w&~T for w in zero)==Counter(w&~T for w in plus)
    print('PASS unit region',T,'k',b+2,flush=True)

def allocations():
    total=0
    for m in range(1,11):
        for j,d,l in combinations_with_replacement(range(m+1),3):
            for c in [F(1,5),F(3,4),F(8,9)]:
                tests = [F(1)] if j==l else [c,(1+c)/2] if j==d else [c/2,c*F(999,1000)]
                for w in tests:
                    blocks=[(j,F(0))] if j else []
                    if d>j:
                        late=(1+max(c,w/c))/2 if d<l else F(1)
                        blocks.append((d-j,w/late))
                        if l>d:blocks.append((l-d,late))
                    elif l>j:blocks.append((l-j,w))
                    blocks.extend([(1,F(1))]*(m-l))
                    assert sum(n for n,q in blocks)==m
                    # Direct knapsack convolution of all private site allocations.
                    curve=[F(1)]
                    for n,q in blocks:
                        dest=[F(0)]*(len(curve)+n)
                        for a,val in enumerate(curve):
                            for s in range(n+1):
                                dest[a+s]=max(dest[a+s],val*(q if s<n else F(1)))
                        curve=dest
                    assert next(i for i,v in enumerate(curve) if v>0)==j
                    assert curve[j]==w
                    assert next(i for i,v in enumerate(curve) if v>=c)==d
                    assert next(i for i,v in enumerate(curve) if v==1)==l
                    total+=1
    print('PASS allocated grouped profiles',total)
    census=0
    for m in range(1,9):
        for qs in combinations_with_replacement([F(i,5) for i in range(6)],m):
            w=[prod(qs[s:],start=F(1)) for s in range(m+1)]
            j=next(i for i,u in enumerate(w) if u)
            l=w.index(1)
            for c in (F(1,2),F(3,4),F(9,10)):
                d=next(i for i,u in enumerate(w) if u>=c)
                if d>j:
                    assert w[j]**(l-d+1) < c**(l-j)
                    census+=1
    print('PASS strict product ceiling cases',census)
if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required')
    physical(D,True)
    physical(E,False)
    allocations()

