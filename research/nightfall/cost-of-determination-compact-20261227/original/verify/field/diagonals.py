"""Two expansions of a mixed derivative. Only integer arithmetic.
Formal atomic quadrature tests the chain-rule terms, not continuity along a diagonal.
For F_i=sum_x w_ix exp(sum_j t_j c_ixj) compare p(F) differentiated by
expanding products of exponentials with the sum over partitions of the t slots.
"""
from itertools import product,permutations
from math import prod
from functools import lru_cache

def partitions(n):
    if n==0:
        yield ()
        return
    for blocks in partitions(n-1):
        yield blocks+((n-1,),)
        for j,b in enumerate(blocks):
            yield blocks[:j]+(b+(n-1,),)+blocks[j+1:]

def direct(poly,w,c,n):
    # Independent expansion with no partition recursion.
    result=0
    for scalar,word in poly:
        for loc in product(range(len(w[0])),repeat=len(word)):
            terms=tuple(zip(word,loc))
            result+=scalar*prod(w[i][x] for i,x in terms)*prod(
                sum(c[i][x][j] for i,x in terms) for j in range(n))
    return result

def by_blocks(poly,w,c,n):
    @lru_cache(None)
    def deriv(i,block):
        return sum(w[i][x]*prod(c[i][x][j] for j in block) for x in range(len(w[i])))
    terms=[]
    for pi in partitions(n):
        value=0
        for scalar,word in poly:
            for slots in permutations(range(len(word)),len(pi)):
                assignment=dict(zip(slots,pi))
                value+=scalar*prod(deriv(i,assignment.get(k,())) for k,i in enumerate(word))
        terms.append((pi,value))
    return terms

def run():
    w=[[2,-1,3],[1,4,-2],[-3,1,1]]
    poly=[(3,(0,0,1,2)),(-2,(1,1,0)),(7,(0,2)),(-5,(0,)),(1,())]
    N=0; failures=0
    for seed in range(5):
        for n in range(1,7):
            c=[[[((i+2)*(x+3)+(seed+1)*(j+1)+i*x*j)%7-3 for j in range(n)] for x in range(3)] for i in range(3)]
            if seed==4:
                c=[[[v if x==j%3 else 0 for j,v in enumerate(cc)] for x,cc in enumerate(row)] for row in c]
            val=direct(poly,w,c,n)
            terms=by_blocks(poly,w,c,n)
            assert len(terms)==[1,1,2,5,15,52,203][n]
            assert val==sum(v for pi,v in terms)
            if seed==4:
                for pi,v in terms:
                    if any(len(set(i%3 for i in b))>1 for b in pi):assert v==0
            if n>=2 and sum(v for pi,v in terms if len(pi)==1)!=val:failures+=1
            N+=len(terms)
    assert failures>0
    print('PASS 30 direct vs partition expansions through order six,',N,'terms')
    print('PASS distinct-support controls, omitting split terms breaks',failures,'cases')
    # Smooth separated bumps of the paper. Test integer inequalities after
    # clearing 2^(3 max(i,j)). This does not prove the infinite smooth series.
    for i,j in product(range(1,33),repeat=2):
        t=3*max(i,j)
        assert 2**(t-3*i)+2**(t-3*j) < 2**(t-i)+2**(t-j)
    print('PASS 1024 scaled support inequalities')
if __name__=='__main__':run()
