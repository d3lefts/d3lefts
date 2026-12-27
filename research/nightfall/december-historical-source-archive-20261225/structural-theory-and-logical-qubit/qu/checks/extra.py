"""Additional checks for the proposed corollaries and the verifier ordering fix."""
import itertools as it
from collections import Counter
from audit import C, D, G, V, check, dot, rank, total

def cut_ranks(cols):
    # One site is fixed on the left. Each other site goes to either side.
    # Extend bases incrementally. The two sets of basis vectors are in echelon order.
    hist = Counter()
    def add(B,x):
        for v in B:
            x=min(x,x^v)
        if x==0:
            return B
        return tuple(sorted(B+(x,),reverse=True))
    def visit(j,left,right):
        if j==len(cols):
            if right:
                hist[len(left)+len(right)-7]+=1
            return
        visit(j+1,add(left,cols[j]),right)
        visit(j+1,left,add(right,cols[j]))
    visit(1,(cols[0],),())
    check(sum(hist.values())==2**(len(cols)-1)-1 and min(hist)==1, 'cut ranks')
    print('Length',len(cols),'nontrivial cuts by excess rank:',dict(sorted(hist.items())))

def stab18():
    # Independent physical Pauli check. For the S phase on bit 1 a stabilizer
    # has X label c(g), Z label b with sum_{j in b} a_j = (g_1,0,...,0).
    n=len(D)
    z=[[],[]]
    for b in range(1<<n):
        l=total(a for j,a in enumerate(D) if b>>j&1)
        if l in (0,1):
            z[l].append(b)
    X=[sum(dot(a,g)<<j for j,a in enumerate(D)) for g in range(128)]
    print('D1 weights across the 34 cut:',dict(sorted(Counter(X[g].bit_count()
          for g in range(128) if dot(34,g)).items())))
    ranks=[]
    for phase in (0,1):
        groups=[[] for _ in range(n+1)]
        for g,x in enumerate(X):
            for b in z[g&phase]:
                groups[(x|b).bit_count()].append((x<<n)|b)
        check(sum(map(len,groups))==1<<n,'stabilizer size')
        dims=[rank(it.chain.from_iterable(groups[:k+1])) for k in (5,6,7)]
        ranks.append(dims)
        print('D1',('constant','S on first message bit')[phase], 'physical stabilizer ranks at k = 5,6,7:',dims)
    check(ranks[0][0]<ranks[0][1]==18 and ranks[1][1]==17 and ranks[1][2]==18,'D1 orders')

def order_test():
    # The source's rule accepts u>s[-1]. Reverse the iterable as a negative control.
    Y = sorted(y for y in range(1,128) if dot(y,G[0])*dot(y,V[0]))
    for order in (Y,Y[::-1]):
        count=short=0
        for t in it.combinations(order,5):
            u=total(t)
            if u in Y and u>t[-1]:
                count+=1
                short+=u in t
        print('First Y,', 'ascending' if order==Y else 'descending',
              'candidates and repeated masks:',count,short)
        check((count,short)==((27776,0) if order==Y else (166160,27280)),'ordering control')

if __name__=='__main__':
    stab18()
    for cols in [C,D]:
        cut_ranks(cols)
    order_test()
    print('All additional checks passed.')
