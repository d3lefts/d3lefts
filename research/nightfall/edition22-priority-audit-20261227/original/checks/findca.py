from itertools import product,combinations
from random import Random
from collections import Counter
pairs=list(combinations(range(5),2))
rng=Random(22)
def cost(a):return 90-sum(len({(x[i],x[j]) for x in a}) for i,j in pairs)
for restart in range(90):
    a=[[rng.randrange(3) for i in range(5)]for j in range(11)]
    for loop in range(2200):
        cc=cost(a)
        if not cc:
            print(' '.join(''.join(map(str,x))for x in a));raise SystemExit
        i=rng.randrange(11);j=rng.randrange(5)
        old=a[i][j];a[i][j]=rng.randrange(3)
        if cost(a)>cc and rng.random()>0.037: a[i][j]=old
raise Exception('not reached')
