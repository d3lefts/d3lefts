"""Integer-only certificate of the two new trades; no MILP dependency."""
from itertools import product, combinations
from collections import Counter
from math import comb
# tuple: (1-based axes i,j, binary z_i,z_j, signed coefficient)
# z_i=1 signifies y_i=0, and z_i=0 signifies y_i in {1,2}.
LOW=[(1,2,1,0,1),(1,2,1,1,-3),
     (1,3,0,1,-1),(1,3,1,0,-1),(1,3,1,1,-1),
     (1,4,0,0,1),(1,5,1,1,1),
     (2,3,1,1,1),(2,4,1,1,1),
     (2,5,0,1,-1),(2,5,1,0,-1),(2,5,1,1,-1),
     (3,4,1,1,1),(3,5,1,1,1),(4,5,1,1,1)]
HIGH=[(1,2,0,1,2),(1,2,1,0,2),
      (1,3,1,0,-1),(1,4,1,0,-1),(1,5,1,0,-1),
      (2,3,1,0,-1),(2,4,1,0,-1),
      (2,5,0,0,1),(2,5,0,1,1),(2,5,1,1,1),
      (3,4,0,1,-1),(3,5,1,0,-1),(4,5,0,1,-1)]
words=list(product(range(3),repeat=5))
pairs=list(combinations(range(5),2))
def validate(rows,expected):
    c={(i-1,j-1,a,b):v for i,j,a,b,v in rows}
    assert len(c)==len(rows)
    terms={(i,j,a,b):c.get((i,j,int(a==0),int(b==0)),0)
           for i,j in pairs for a,b in product(range(3),repeat=2)}
    minus=sum(max(0,-min(terms[i,j,a,b] for a,b in product(range(3),repeat=2))) for i,j in pairs)
    plus=sum(max(0,max(terms[i,j,a,b] for a,b in product(range(3),repeat=2))) for i,j in pairs)
    drops=-sum(min(0,v) for v in terms.values())
    adds=sum(max(0,v) for v in terms.values())
    assert (minus,plus,drops,adds)==expected and drops==adds+1
    delta={y:sum(terms[i,j,y[i],y[j]] for i,j in pairs) for y in words}
    assert sum(delta.values())==-27
    assert min(delta[y] for y in words if y[:2]!=(0,0) or y==(0,)*5)>=0
    # For every possible location and actual unique word, verify that
    # coordinate permutations and trit translations preserve the claim.
    cases=0
    for i,j in pairs:
        order=[i,j]+[k for k in range(5) if k not in (i,j)]
        for w in words:
            assert all(delta[tuple((y[k]-w[k])%3 for k in order)]>=0
                       for y in words if y==w or y[i]!=w[i] or y[j]!=w[j])
            cases+=1
    available=14**2*4**3
    assert available>=minus+plus  # enough disjoint bought/unbought copies for every axis-pair
    print('PASS',expected,'label class requirements; 243 differences and',cases,'unique patterns',sorted(Counter(delta.values()).items()))
    return minus,plus
lo=validate(LOW,(5,8,13,12)); hi=validate(HIGH,(8,3,16,15))
B=[comb(5,i)*8**(5-i)*14**i for i in range(6)]
L=sum(B[:2]);H=L+B[2]
# Old trade is seven purchased and six unpurchased classes.
good=lambda q:any(q-L>=m and H-q>=p for m,p in (lo,(7,6),hi))
valid=[q for q in range(L+1,H+1) if good(q)]
assert (min(valid),max(valid),len(valid))==(319493,1323005,1003513)
assert len(valid)==max(valid)-min(valid)+1
remaining=[q for q in range(L+1,H+1) if not good(q)]
print('PASS exact 4374-pair proof extends to',min(valid),max(valid),len(valid),'demands; unresolved',remaining)
