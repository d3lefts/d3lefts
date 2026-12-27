"""Independent exact small-instance check of the weighted two-draw inequality.
This is an instance checker only, never a general theorem certificate.
"""
from itertools import product
from fractions import Fraction as F
import json

laws = [((F(1,2),F(1,2)),(F(1,2),F(1,2))),
        ((F(1,17),F(16,17)),(F(2,7),F(5,7))),
        ((F(1,101),F(100,101)),(F(1,11),F(10,11)))]
weights = [(F(1),F(1)),(F(1),F(3)),(F(7,2),F(1,5))]
words = list(product([0,1],repeat=2))
checks=0
max_slack=F(0)
for law in laws:
    masses={x: law[0][x[0]]*law[1][x[1]] for x in words}
    for values in product([0,1],repeat=4):
        f=dict(zip(words,values))
        for w in weights:
            lhs=F(0)
            for x in words:
                for y in words:
                    if f[x] != 1 or f[y] != 0: continue
                    # a_i(x) = 1 is a certificate for every Boolean output
                    den=sum(w[i] for i in range(2) if x[i] != y[i])
                    assert den>0
                    lhs += masses[x]*masses[y]/den
            rhs=F(0)
            for i in range(2):
                directed=sum(masses[x]*law[i][z] for x in words for z in [0,1]
                             if f[x]==1 and f[tuple(z if k==i else x[k] for k in range(2))]==0)
                rhs+=directed/w[i]
            assert lhs<=rhs, (law,values,w,lhs,rhs)
            max_slack=max(max_slack,rhs-lhs)
            checks+=1
print(json.dumps({'status':'PASS','exact_checks':checks,
                  'laws':len(laws),'functions_per_law':16,'weight_sets':len(weights),
                  'maximum_rhs_minus_lhs':str(max_slack)},indent=2))
