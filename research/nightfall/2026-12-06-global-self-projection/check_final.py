"""Exact finite checks of randomized initialization example, standard library only."""
from fractions import Fraction as F
from itertools import product
for d in (2,3,5,11):
    P=[F(i,d) for i in range(d+1)]
    states=list(range(d+1))+['b']
    original={i:{0:1-P[i],'b':P[i]} for i in range(d+1)}
    original['b']={'b':F(1)}
    replacement={0:{0:F(1)},1:{2:F(1)},2:{2:F(1)}}
    def trace(K,initial,word,record):
        mass=initial.copy()
        for a in word:
            nxt={}
            for s,w in mass.items():
                if record(s)==a:
                    for t,p in K[s].items(): nxt[t]=nxt.get(t,F(0))+w*p
            mass=nxt
        return sum(mass.values(),F(0))
    for state in states:
        mix={2:F(1)} if state=='b' else {0:1-P[state],1:P[state]}
        for h in range(1,7):
            for w in product((0,1),repeat=h):
                assert trace(original,{state:F(1)},w,lambda s:int(s=='b'))==trace(replacement,mix,w,lambda s:int(s==2))
    assert len(set(P))==d+1
print('PASS randomized initialization: 4 exact rational families, all initial states and binary record words through length six.')
