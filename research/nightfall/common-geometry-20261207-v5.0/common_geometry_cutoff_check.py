"""Exact finite controls for higher-DD parity and the matching-scale exception.
Theorems in manuscript prove all multiset sizes and all positive integers; these
checks are supplementary, not substitutes for the proof.
"""
from itertools import combinations_with_replacement
from fractions import Fraction

def poly(xs):
    out=[1]
    for x in xs:
        nxt=out+[0]
        for i,a in enumerate(out):nxt[i+1]-=x*a
        out=nxt
    return out

def homogeneous(xs,degree):
    # Compute via products of geometric series, independently of reciprocal recurrence.
    h=[1]+[0]*degree
    for x in xs:
        for j in range(1,degree+1):h[j]+=x*h[j-1]
    return h

def main():
    multisets=0; exceptional=0
    for m in range(1,9):
        for xs in combinations_with_replacement(range(-3,4),m):
            d=poly(xs); H=homogeneous(xs,2*m+1)
            for j in range(1,len(H)):
                assert sum(d[k]*H[j-k] for k in range(min(j,len(d)-1)+1))==0
            symmetric=xs==tuple(-x for x in xs[::-1])
            pred=m%2==1 and symmetric
            got=m%2==1 and all(H[j]==0 for j in range(1,len(H),2))
            assert got==pred
            multisets+=1;exceptional+=got
    repeat=[]; pairs=0
    for r in range(3,1001):
        x=Fraction(5*(r-1),2*r+1)
        if x.denominator==1:repeat.append((r,int(x)))
    assert repeat==[(7,2)]
    for r in range(3,31):
        M=5*(r-1);k=2*r+2
        for m in range(1,41):
            for n in range(1,m):
                assert m*(M+n)**k!=n*(M+m)**k
                pairs+=1
    print('exact multiset controls:',multisets,'identically exceptional:',exceptional)
    print('coincident-pair matching controls:',998,'exception:',repeat)
    print('distinct positive squared-value matching controls:',pairs)
if __name__=='__main__':main()
