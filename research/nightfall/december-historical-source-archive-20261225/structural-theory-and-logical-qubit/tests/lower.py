"""Exclusions only. Uses exterior coordinates for cubics and sorted XOR sets."""
from itertools import combinations, permutations
from operator import xor
from functools import reduce
from collections import Counter, defaultdict

pairs = ((65,1),(68,3),(72,32),(81,60),(93,27),(98,46),(126,43))
masks = range(1,128)
def total(L):
    return reduce(xor, L, 0)

# A binary signature has bit zero for the parity of the seven constants.
# The other bits are linear forms packed in seven-bit fields.
def signature(mask):
    s = 0
    for j,(g,v) in enumerate(pairs):
        def delta(x):
            return total((u & mask)==mask for u in [x,x^g,x^v,x^g^v])
        c = delta(0)
        s ^= c
        for t in range(7):
            s ^= (delta(1<<t) ^ c) << (1+7*j+t)
    return s

for a in range(7):
    for b in range(a+1):
        assert signature((1<<a)|(1<<b)) == 0
# Alternation also kills every symmetric bilinear contribution.
for a in range(7):
    for b in range(a+1):
        def entry(r,s):
            return total(((g>>r)&(v>>s)&1) for g,v in pairs)
        assert entry(a,b) == (entry(b,a) if a!=b else 0)

columns = {}
for tr in combinations(range(7),3):
    columns[tr] = signature(sum(1<<i for i in tr))
def exterior(a,b,c):
    # Coefficients of square-free degree three modulo degree at most two.
    return total(sig for tr,sig in columns.items()
                 if total((a>>i)&(b>>j)&(c>>k)&1 for i,j,k in permutations(tr)))

spaces, sigs = set(), Counter()
raw = independent = 0
for a,b,c in combinations(masks,3):
    raw += 1
    if a^b == c:
        continue
    independent += 1
    space = frozenset((a,b,c,a^b,a^c,b^c,a^b^c))
    if space not in spaces:
        spaces.add(space)
        sigs[exterior(a,b,c)] += 1
translated = set(sigs) & {1^s for s in sigs}
print('triples, independent, spaces, signatures, target, translate intersection')
print(raw, independent, len(spaces), len(sigs), sigs[1], len(translated))
assert (raw,independent,len(spaces),len(sigs),sigs[1],len(translated)) == (
    333375,330708,11811,10969,0,0)

# Each field in tag[y] holds y if y is in the corresponding Y-set and 0 otherwise.
Y = [{y for y in masks if (y&g).bit_count()%2 and (y&v).bit_count()%2}
     for g,v in pairs]
assert all(len(ys)==32 for ys in Y)
tag = {y:sum(y<<(7*i) for i,ys in enumerate(Y) if y in ys) for y in masks}
assert all(sum(y in ys for ys in Y)%2 == 0 for y in masks)
print("index, five-sets, zero-sum six-sets, completions")
hits = Counter()
n5 = n6 = 0
for i,ys in enumerate(Y):
    extra = sorted(set(masks) - ys)
    tails = defaultdict(list)
    for length in (0,1,2):
        for tail in combinations(extra,length):
            tails[total(tag[y] for y in tail)].append(tail)
    fives = sixes = count = 0
    for five in combinations(sorted(ys),5):
        fives += 1
        sixth = total(five)
        if sixth <= five[-1] or sixth not in ys:
            continue
        sixes += 1
        first = five+(sixth,)
        for tail in tails.get(total(tag[y] for y in first),()):
            O = frozenset(first+tail)
            assert all(total(O & zs) == 0 for zs in Y)
            count += 1
            hits[O] += 1
    print(i+1,fives,sixes,count)
    n5 += fives
    n6 += sixes
hist = Counter(sum(len(O & ys) for ys in Y)//2 for O in hits)
survivors = sum(v for k,v in hist.items() if k%2)
print("totals, distinct, odd survivors",n5,n6,sum(hits.values()),len(hits),survivors)
print("sum of half-sizes -> distinct counts", sorted(hist.items()))
assert (n5,n6,sum(hits.values()),len(hits),survivors)==(1409632,194432,12,6,0)
assert hist == {8:6}
