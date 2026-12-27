"""Physical partial traces in Gaussian integers, with exact quadratic irrationals.
No packages required. The inputs below are literal physical columns and phases.
Run without -O. Ratios (a,b,d) in the logs mean (a+b*sqrt(2))/d.
"""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError('Run without -O')
LONG=(127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4)
SHORT=(4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64)
MASKS=(1,3,32,60,27,46,43)
UNITS=((1,0),(0,1),(-1,0),(0,-1))

def f(x):
    a,b,c,d,e,q,t=[int(bool(x & 2**j)) for j in range(7)]
    return (b*q*(d^t)^b*(a^d)*(a^e)^c*q*(a^e^q)^a*t^c*q^q*t)

def encode(cols):
    return [sum(1<<j for j,a in enumerate(cols) if (a&x).bit_count()%2)
            for x in range(128)]

def retained(words,limit,n,half):
    # A nonzero reduced off-diagonal element requires two words from
    # opposite halves with the same erased substring. Their XOR is a
    # cross codeword whose entire support is retained.
    out=defaultdict(set)
    for w in words[half:]:
        d=w.bit_count()
        if d>limit:
            continue
        left=[1<<j for j in range(n) if not w>>j&1]
        for r in range(limit-d+1):
            for extra in combinations(left,r):
                out[d+r].add(w+sum(extra))
    return out

def trace(rows,cols,mask):
    # Partial trace of the unnormalised outer product. Traced bits must agree.
    right=defaultdict(list)
    for word,power in cols:
        right[word&~mask].append((word&mask,power))
    entries={}
    for word,power in rows:
        for idx,other in right.get(word&~mask,()):
            key=(word&mask,idx)
            u,v=UNITS[(power-other)%4]
            x,y=entries.get(key,(0,0))
            entries[key]=(x+u,y+v)
    return {k:v for k,v in entries.items() if v!=(0,0)}

def norm(M,N):
    # At the sizes tested the sparse matrix is a weighted partial permutation.
    # Check this directly before summing its singular values.
    assert len(set(x for x,y in M))==len(set(y for x,y in M))==len(M)
    return exact_norm(Counter(M.values()),N)

def exact_norm(values,N):
    # Sum the lengths of Gaussian integers as an exact linear combination
    # of square roots of square-free positive integers, divided by N.
    radicals=Counter()
    for (x,y),m in values.items():
        r=x*x+y*y
        if r:
            d=next(k for k in range(isqrt(r),0,-1) if r%(k*k)==0)
            radicals[r//(d*d)]+=m*d
    if set(radicals)<={1,2}:
        a,b=radicals[1],radicals[2]
        d=gcd(gcd(a,b),N)
        return (a//d,b//d,N//d)
    return (tuple(sorted(radicals.items())),N)

def bounds(q):
    # Integer enclosures. Ties in the quadratic field are handled exactly.
    D=2**60
    terms,n=(q if len(q)==2 else (((1,q[0]),(2,q[1])),q[2]))
    lo=hi=0
    for r,m in terms:
        k=isqrt(r*D*D)
        lo+=m*k
        hi+=m*(k+int(k*k!=r*D*D))
    return Fraction(lo,D*n),Fraction(hi,D*n)

def bigger(a,b):
    if a==b:
        return False
    if len(a)==2 or len(b)==2:
        lo,hi=bounds(a); l,h=bounds(b)
        assert hi<l or h<lo, (a,b)
        return lo>h
    x=a[0]*b[2]-b[0]*a[2]
    y=a[1]*b[2]-b[1]*a[2]
    if y<0:
        return x>0 and x*x>2*y*y
    if y>0:
        return x>=0 or 2*y*y>x*x
    return x>0

zero,one,root=(0,0,1),(1,0,1),(0,1,2)
def best(qs):
    val=zero
    for q in qs:
        if bigger(q,val):
            val=q
    return val

def single(cols,base):
    words=encode(cols)
    assert len(set(words))==128 and min(w.bit_count() for w in words[1:])==5
    W=retained(words,base+1,len(cols),64)
    assert min(W)==base and len(W[base])==7
    print('Local length',len(cols),'candidate regions:',{n:len(W[n]) for n in sorted(W)})
    for name,ph,expected in [('constant',lambda x:0,one),('sign',lambda x:2*int(x==0),(31,0,32)),
                ('S',lambda x:x&1,one),('hide',lambda x:2*f(x),zero),('quarter turn',f,root)]:
        tab=list(zip(words,map(ph,range(128))))
        L,R=tab[:64],tab[64:]
        profile=[]
        for n in sorted(W):
            hist=Counter()
            for S in W[n]:
                M=trace(L,R,S)
                v=norm(M,64)
                # Independent erasure criterion on the complementary system.
                ok=trace(L,L,~S)==trace(R,R,~S) and not trace(L,R,~S)
                assert (v==one)==ok
                hist[v]+=1
            profile.append(best(hist))
        assert profile==[expected,one],(name,profile)
        print('  ',name,profile)
    # Lift of the exact support pair check to all short-block cosets.
    if len(cols)==18:
        lab=lambda x: ((x&34).bit_count()%2, x>>6)
        U=[x for x in range(128) if lab(x)==(0,0)]
        assert len(U)==32
        gens=[g for g in U if 0<words[g].bit_count()<=6]
        def cover(g):
            free={0}
            for a in cols:
                if (a&g).bit_count()%2:
                    free|={x^a for x in free}
            return set().union(*({x^a for x in free} for a in (0,)+cols))
        cheap=[x for x in gens if words[x].bit_count()==5 and len(cover(x))==128]
        span={0}
        for a in cheap:
            span|={x^a for x in span}
        assert span==set(U)
        print('   rank-five coset generators',cheap)
        for g in (27,65):
            assert words[g].bit_count()<=6
            sums=Counter()
            for x in range(128):
                sums[lab(x)] += (-1 if x==0 or x==g else 1)
            assert sorted(sums.values())==[30,30,32,32]
            print('   shift',g,'coset sums',sorted(sums.values()))
        assert {lab(g) for g in (27,65)}=={(0,1),(1,0)}
        assert [g for g in range(128) if lab(g)[0] and words[g].bit_count()<=6]==[27]
    return W

def double(cols,base):
    # Encode the full 13-bit message, using only a single physical label in D2.
    local=encode(cols if cols==LONG else cols[:-1])
    width=22 if cols==LONG else 17
    X=[]; Y=[]; words=[]
    for t in (0,64):
        for y in range(t,t+64):
            for x in range(t,t+64):
                w=local[x]|(local[y]<<width)
                if cols==SHORT and t:
                    w|=1<<34
                words.append(w)
                X.append(f(x)); Y.append(f(y))
    assert len(set(words))==8192
    n=35 if cols==SHORT else 44
    W=retained(words,base+1,n,4096)
    assert sorted(W)==[base,base+1] and len(W[base])==49
    assert len(W[base+1])==(1302 if n==35 else 1386)
    print('Two-block length',n,'candidate regions:',{k:len(W[k]) for k in sorted(W)})
    # Build physical equal-erasure-substring pairs. Because the code has
    # distance 5, and |S| <= b+1, only one cross word fits in each region.
    # Verify uniqueness using the full physical words. Sum all matrix entries
    # in the computational basis for each phase on the 8192 words.
    targets={'single sign':[(2047,0,2048)]*2,
        'coupled':[(15,17,64),root], 'product':[(1,0,2),root],
        'one hidden':[zero,one], 'one hidden and one partial':[zero,root],
        'both hidden':[zero,zero], 'one partial':[root,one], 'constant':[one,one]}
    phs={'single sign':[2]+[0]*8191,
         'coupled':[a^b for a,b in zip(X,Y)],'product':[a+b for a,b in zip(X,Y)],
         'one hidden':[2*a for a in X], 'one hidden and one partial':[2*a+b for a,b in zip(X,Y)],
         'both hidden':[2*(a+b) for a,b in zip(X,Y)], 'one partial':X, 'constant':[0]*8192}
    half=4096
    cross=[(g,w) for g,w in enumerate(words) if g>=half and w.bit_count()<=base+1]
    for delta in [0,1]:
        hist={key:Counter() for key in targets}
        witness={key:{} for key in targets}
        # Windows with the same shift and partition of H have identical
        # singular values. Classify by exact kernels before direct evaluation.
        classes=Counter()
        reps={}
        for S in sorted(W[base+delta]):
            gs=[g for g,w in cross if w&~S==0]
            assert len(gs)==1
            g=gs[0]
            ker=tuple(x for x in range(half) if not (words[x]&S))
            ident=(g,ker)
            classes[ident]+=1
            reps[ident]=S
        print('   k =',base+delta,'distinct (shift,kernel) pairs',len(classes))
        for (g,ker),mult in classes.items():
            S=reps[(g,ker)]
            for key,powers in phs.items():
                M=Counter()
                # Use a sparse outer product. The retained column for input x
                # is the retained row XOR the fixed physical shift.
                vals=defaultdict(lambda:[0,0])
                for x in range(half):
                    re,im=UNITS[(powers[x]-powers[x^g])%4]
                    val=vals[words[x]&S]
                    val[0]+=re
                    val[1]+=im
                # Only exact small Gaussian integers occur.
                for z in vals.values():
                    M[tuple(z)]+=1
                ratio=exact_norm(M,half)
                hist[key][ratio]+=mult
                witness[key].setdefault(ratio,S)
        for key,qs in hist.items():
            assert best(qs)==targets[key][delta],(key,qs)
            print('   ',key,best(qs))
        # Cross-check representatives of every distinct value, including all
        # maxima. Use the literal partial trace without the cross-shift or
        # kernel simplifications, and compare the two complementary states.
        for name,values in witness.items():
            T=list(zip(words,phs[name]))
            assert sum(hist[name].values())==len(W[base+delta])
            for ratio,S in values.items():
                assert norm(trace(T[:half],T[half:],S),half)==ratio
                assert not trace(T[:half],T[half:],~S)
                equal=trace(T[:half],T[:half],~S)==trace(T[half:],T[half:],~S)
                assert (ratio==one)==equal
    # Extend the first minimum region by a site detecting each kernel.
    S=min(W[base])
    for _ in range(2):
        v=next(x for x in range(1,half) if not (words[x]&S))
        S|=words[v]&-words[v]
    assert len({w&S for w in words})==len(words)
    for key,value in phs.items():
        T=list(zip(words,value))
        assert norm(trace(T[:half],T[half:],S),half)==one
        assert trace(T[:half],T[:half],~S)==trace(T[half:],T[half:],~S)
        assert not trace(T[:half],T[half:],~S)
    print('   k =',base+2,'full recovery on one physical region for all tested phases')

def rank_one_checks():
    # For nonnegative off-diagonal c, subtract the rank-one subnormalized
    # matrix with entries p,c,c,c^2/p. A nonnegative remainder is diagonal.
    count=0
    for den in range(1,26):
        for num in range(den+1):
            p=Fraction(num,den)
            for j in range(den+1):
                c=Fraction(j,den)
                if c*c>p*(1-p):
                    continue
                if p==0:
                    assert c==0
                else:
                    e=c*c/p
                    assert p*e==c*c and 1-p-e>=0
                    assert (p+e)**2-(p*p+e*e)==2*c*c
                count+=1
    print('Rational boundary and ensemble checks:',count)

if __name__=='__main__':
    print('Each triple (a,b,d) represents (a+b sqrt(2))/d.')
    for local,b in [(SHORT,6),(LONG,9)]:
        single(local,b)
    assert [sum(f(x)^f(x^v) for x in range(64)) for v in MASKS]==[24]*6+[32]
    rank_one_checks()
    double(SHORT,11)
    double(LONG,18)
    print('Physical trace checks passed.')
