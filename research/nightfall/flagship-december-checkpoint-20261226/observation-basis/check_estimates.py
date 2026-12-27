#!/usr/bin/env python3
"""Piecewise linear unit-Lipschitz targets, using one fixed finite grid for each n.
The reference solution uses scaled integers. The interval length is normalized to
one, with 3n equal edges. Multiply heights by 24*n*n to get the stored units."""
from itertools import product

def partitions(n):
    def grow(t):
        if len(t)==n:yield t
        else:
            for a in range(2+max(t,default=-1)):
                yield from grow(t+(a,))
    return grow(())
def verify(n):
    letters=tuple(range(n))
    grid=[2*i+1-n for i in letters]  # distinct; abs < n
    r=2*n
    cnt=0
    for t in partitions(n):
        cnt+=1
        centres=[grid[i] for i in t]
        for c in centres:
            vals=(0,c-r,c+r,0)
            assert max(abs(x-y) for x,y in zip(vals,vals[1:])) <= 8*n
            costs=[max(abs(u-y) for y in vals) for u in grid]
            assert min(costs)==r and [u for u,e in zip(grid,costs) if e==r]==[c]
            assert all(e==r or e>=r+2 for e in costs)
        assert all((centres[i]==centres[j])==(t[i]==t[j]) for i,j in product(letters,repeat=2))
    return cnt

# Four cells. Enumerate every labelled terminal answer and check
# its exact minimax error against both ends in every cell.
def four_cells():
    grid=(-3,-1,1,3)
    for t in partitions(4):
        costs=[]
        for answer in product(grid,repeat=4):
            cost=max(abs(answer[i]-(grid[t[i]]+d)) for i,d in product(range(4),(-8,8)))
            costs.append((cost,answer))
        assert min(costs)[0]==8 and sum(e==8 for e,v in costs)==1
        assert sorted(e for e,v in costs)[1]>=10
    print('PASS all 15 by 256 terminal answers for four cells, unique optima and discrete gap')
counts=[verify(n) for n in range(1,10)]
assert counts==[1,2,5,15,52,203,877,4140,21147]
print('PASS',sum(counts),'Lipschitz targets through 9 cells',counts)
four_cells()

