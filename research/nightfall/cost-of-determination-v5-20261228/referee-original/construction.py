"""Explicit lower witnesses for the referee deduction. No extrapolation to other N."""
from itertools import combinations
from math import comb
from fractions import Fraction
U=set(range(1,33))

def verify(p,a,F):
    # Choose each p-subset of each row, and minimize the cardinality
    # of the union. The complement rows lose <=a points automatically.
    from itertools import product
    prices=[len(set().union(*choices)) for choices in product(*(list(combinations(row,p)) for row in F))]
    cp=min(prices)
    assert cp==p+a and (len(F)-1)*p<cp
    # There are no simultaneous misses. Every missed row has a private a-set.
    misses=[comb(len(U-r),a) for r in F]
    assert min(misses)>0
    assert all(len(U-(r|s))<a for r,s in combinations(F,2))
    good=comb(32,a)-sum(misses)
    assert good>0 and 32-a>=p
    # Added rows are U minus a good a-set. They each remove that one
    # point on level a. Each old row continues to have private a-sets.
    h=good+len(F)
    ratio=Fraction(h,len(F))
    print('p',p,'a',a,'choices',len(prices),'Cp',cp,'C1',a+1,'private counts',misses,
          'complements',good,'H1',h,'Hp',len(F),'ratio',ratio)
    caps=[(Fraction(comb(32,b),m),b,m) for m in range(1,34) for b in range(33-p)
          if b+p<=m*p and (m,b)!=(len(F),a)]
    print('largest competing layer or size (cap, layer, size)',max(caps))
    assert max(caps)[0]<ratio
    return ratio
if __name__=='__main__':
    assert verify(13,16,[set(range(i,i+14)) for i in (1,10,19)])==200359978
    assert verify(14,14,[set(range(1,17)),set(range(17,33))])==235717681
