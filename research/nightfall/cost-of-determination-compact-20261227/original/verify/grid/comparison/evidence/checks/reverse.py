"""Set cover on labelled nonempty universes -> budget-two certificate problem."""
from itertools import combinations
if not __debug__: raise RuntimeError('enable assertions')
n=m=0
for d in range(1,5):
    full=(1<<d)-1
    # No duplicates needed. Empty sets allowed.
    for mask in range(1<<(1<<d)):
        sets=[s for s in range(full+1) if mask>>s&1]
        if not all(any(s>>i&1 for s in sets) for i in range(d)):continue
        n+=1
        rows=[(1<<d)|(s^full) for s in sets]
        cheap=[0]+[1<<i for i in range(d)]
        assert all((1<<d)&e for e in rows)
        # Covers can be tested from the 1-unit purchases alone, except for the empty universe.
        if d<=3 or len(sets)<=5:
            for k in range(1+len(sets)):
                for J in combinations(range(len(sets)),k):
                    x=0
                    for j in J:x|=sets[j]
                    y=all(any(not (rows[j]&u) for j in J) for u in cheap)
                    assert y==(x==full)
                    m+=1
        assert all(any(not (e&u) for e in rows) for u in cheap)
print('PASS',n,'coverable finite families through four elements at optimum two')
print('PASS',m,'subfamily correspondences through three elements or up to five sets on four elements')
