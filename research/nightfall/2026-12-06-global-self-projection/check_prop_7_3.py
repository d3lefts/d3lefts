"""Finite exact controls for Proposition 7.3, using rational log expressions.
Entropy is a formal rational linear combination of log2(prime), with no
floating-point evaluation. Checks formulas and the attaining product mixture;
the universal lower bound is the analytic concavity argument in the manuscript.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


def prime_exp(m):
    out = Counter()
    d = 2
    while d*d <= m:
        while m%d == 0:
            out[d] += 1
            m //= d
        d += 1
    if m > 1:
        out[m] += 1
    return out


def add(*terms):
    out = defaultdict(F)
    for term in terms:
        for p,c in term.items():
            out[p] += c
    return {p:c for p,c in out.items() if c}


def scale(c, term):
    return {p:c*v for p,v in term.items() if c*v}


def log(q):
    q = F(q)
    return add(prime_exp(q.numerator), scale(-1, prime_exp(q.denominator)))


def entropy(probs):
    assert sum(probs) == 1
    return add(*(scale(-p, log(p)) for p in probs if p))


def h(p):
    return entropy([p,1-p])


states = 0
for n in range(1,13):
    m = 2**n
    s = F(1,m)
    pairs = list(product(range(m), (0,1)))
    counts = Counter(a*b for a,b in pairs)
    states += len(pairs)
    assert counts[0] == m+1 and all(counts[a]==1 for a in range(1,m))
    actual = add({2:F(n+1)}, scale(-1,entropy([F(c,2*m) for c in counts.values()])))
    target = add({2:F(n,2)}, scale((1+s)/2,h(s/(1+s))))
    assert actual == target
    p0,pA,pB = s/(1+s),(1-s)/(1+s),s/(1+s)
    atoms = Counter((int(a!=0),b) for a,b in pairs if a*b==0)
    assert [F(atoms[x],m+1) for x in ((0,0),(1,0),(0,1))] == [p0,pA,pB]
    wA,wB = pA/(1-p0),pB/(1-p0)
    assert wA+wB==1
    assert (wA*p0+wB*p0,wA*(1-p0),wB*(1-p0)) == (p0,pA,pB)
    # Each arm has exactly one fixed coordinate, hence is a product law.
    # Concavity upper bound on conditional entropy is attained by both arms.
    upper = scale((1+s)/2, add(entropy([p0,pA,pB]),scale(-1,h(p0))))
    assert upper == scale(F(1,2),h(s))
print(f'PASS Proposition 7.3: 12 dimensions, {states} enumerated (a,b) states, exact formal logarithm identities and attaining mixtures.')
