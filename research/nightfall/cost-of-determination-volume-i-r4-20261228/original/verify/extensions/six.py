"""Proposition 23.5. Integer incidence tests and exact rational feature probabilities."""
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
from collections import Counter
import re

if not __debug__:
    raise SystemExit("Assertions are required")

def assignments(labels):
    # Every set partition once, independent of the names of the modes.
    if labels == 0:
        yield ()
    else:
        for row in assignments(labels-1):
            for col in range(2+max(row,default=-1)):
                yield row+(col,)

def plans(n):
    return [frozenset(S) for k in range(n+1) for S in combinations(range(n),k)]

def features(n,passed,failed,kind,expected):
    def probability(E,C):
        return Fraction(sum(not E.isdisjoint(S) for S in C),len(C))
    counts=Counter()
    for E in plans(n):
        if 1<=len(E)<=2:
            c=kind(E)
            x,y=probability(E,passed),probability(E,failed)
            assert expected[c]==(x,y) and x<=y
            counts[c]+=1
    assert counts.keys()==expected.keys()
    for k,(a,b) in expected.items():
        print('feature',k,'count',counts[k],'pass',a,'fail',b)
    return counts

def kind(E,width):
    if len(E)==1:return 'single'
    return 'same' if len({x//width for x in E})==1 else 'different'

G=[frozenset(range(4)),frozenset(range(4,8))]
for S in plans(8):
    modes={x//4 for x in S}
    assert (len(modes)>1)==all(S&block for block in G)
print('Quartets. One shared mode per group, 256 plans.')
assert features(8,[frozenset(s) for s in product(*G)],G,lambda E:kind(E,4),
    {'single':(Fraction(1,4),Fraction(1,2)), 'same':(Fraction(1,2),Fraction(1,2)),
     'different':(Fraction(7,16),1)})=={'single':8,'same':12,'different':16}

G=[frozenset([2*i,2*i+1]) for i in range(3)]
P=plans(6)
T=[frozenset(2*j+bit for j,bit in enumerate(w)) for w in product(range(2),repeat=3)]
def accepts(S):
    return any(g<=S for g in G)
def mode_set(S):
    return frozenset(k for k,t in enumerate(T) if t&S)
assert all(len(mode_set({i}))==4 for i in range(6))
assert len(set(T))==8
assert all(accepts(S)==(len(mode_set(S))>7) for S in P)
assert sum(map(accepts,P))==37
assert all(accepts(S|{x}) and not accepts({x}) for x in range(6) for S in [{x^1}])
assert all(mode_set(S)==frozenset(range(8))-{T.index(frozenset(range(6))-S)} for S in T)
assert mode_set(G[0])==frozenset(range(8))
assert mode_set(T[0])==frozenset(range(7))
print('Three pairs. 64 plans, 37 pass, 27 fail. Eight triples, four per label.')

# Check the incidence data used in both panels, including the chosen rows.
s=(Path(__file__).resolve().parents[2]/'paper/sixmodes.tex').read_text()
draw=re.search(r'\\def\\triplesix\{([0-9/,]+)\}',s)[1]
cols=[tuple(map(int,c.split('/'))) for c in draw.split(',')]
assert cols==[(j,*sorted(t)) for j,t in enumerate(T)]
assert r'0/{0,1}/' in s and r'11/{0,2,4}/' in s
assert all((str(i)+'/'+format(i,'03b')) in s for i in range(8))
print('Plate. The two highlighted plans hit 8 and 7 columns respectively.')

# If two plans of opposite status impose an identical set of requests,
# no function of that set (even nonlinear) can realize the decision.
count=Counter()
for a in assignments(6):
    status=[set(),set()]
    for S in P:
        status[accepts(S)].add(frozenset(a[i] for i in S))
    collision=bool(status[0]&status[1])
    assert collision==(len(set(a))<6)
    count[len(set(a))]+=1
assert count=={1:1,2:31,3:90,4:65,5:15,6:1}
print('Mode assignments up to renaming',sum(count.values()),'collisions',sum(count.values())-1)
assert features(6,G,T,lambda E:kind(E,2),
    {'single':(Fraction(1,3),Fraction(1,2)), 'same':(Fraction(1,3),1),
     'different':(Fraction(2,3),Fraction(3,4))})=={'single':6,'same':3,'different':12}
print('PASS singleton-mode obstruction and construction')

