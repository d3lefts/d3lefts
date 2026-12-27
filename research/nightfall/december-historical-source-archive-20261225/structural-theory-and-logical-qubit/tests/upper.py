"""Verify the two upper bounds directly on basis phases. No search tables."""
from itertools import product

pairs = [(65,1),(68,3),(72,32),(81,60),(93,27),(98,46),(126,43)]
odd = [3,17,27,31,32,39,49,85,88]
even = [119,122]

def cubic(x):
    a,b,c,d,e,q,t = [(x >> i) & 1 for i in range(7)]
    products = [b*q*(d ^ t), b*(a ^ d)*(a ^ e), c*q*(a ^ e ^ q)]
    return 4*((sum(products) + a*t + c*q + q*t) % 2)

def parity(x):
    return sum((1 if y in odd else 2) * ((x & y).bit_count() % 2)
               for y in odd + even) % 8

def counts(phase):
    return sum((phase[x] - phase[x^g] - phase[x^v] + phase[x^g^v]) % 8 == 4
               for (g,v),x in product(pairs, range(128)))

assert len(set(odd + even)) == 11
for fn in [cubic,parity]:
    values = list(map(fn,range(128)))
    good = counts(values)
    assert good == 896
    values[0] ^= 4
    mutated = counts(values)
    assert mutated == 868
    print(fn.__name__, "passes", good, "single-sign mutation passes", mutated)
