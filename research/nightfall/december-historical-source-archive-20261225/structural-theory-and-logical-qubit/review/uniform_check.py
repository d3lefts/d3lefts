"""Finite validation of the proposed uniform stability argument.
Python 3.11+, standard library only. See the report for the all-m proof.
"""
from itertools import product, combinations
from fractions import Fraction as R
from math import sqrt
from random import Random

def parity(a): return a.bit_count() % 2
def word(cols,m):return sum(parity(m&v)<<j for j,v in enumerate(cols))
def sign(u):
    a,b,c,d,e,q,t = [(u>>i)&1 for i in range(7)]
    return (-1)**((b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2)
def check_code(physical,read,negative,shared):
    phases = {}
    lookup=set()
    for x in range(64):
        i=x^17
        assert word(physical,x+64)^word(physical,i)==word(physical,81)
        code=word(physical,x+64)
        A=sign(i)
        B=sign(x+64)
        u=word(read,x+64)
        assert (A*B==-1)==(u in negative)
        lookup.add(u)
        phases[code]=(A,B)
    assert len(phases)==64 and len(lookup)==16
    assert sum(a*b for a,b in phases.values())==0
    assert all(j in physical for j in read) and len(set(read))==4
    # Independent count of all determining readouts up to size four.
    choices={}
    for r in range(5):
        good=set()
        for S in combinations(sorted(set(physical)),r):
            f={}
            for x in range(64):
                k=word(S,x+64); val=sign(x^17)*sign(64+x)
                if f.setdefault(k,val)!=val:break
            else:good.add(S)
        choices[r]=len(good)
    assert choices[4] and sum(choices[i] for i in range(4))==0
    print('PASS',len(physical)+shared,'sites, determining sets by size',choices)
    for m in range(13,1025):
        budget=(5*m+1) if shared else 9*m
        p=(budget-int(shared))//len(physical)-1
        groups=[(0,*range(i,min(m,i+p))) for i in range(1,m,p)]
        assert len(groups)<=8 and set().union(*map(set,groups))==set(range(m))
        assert max(map(len,groups))*len(physical)+int(shared)<=budget
        assert len(physical)+int(shared)+4*(m-1)<=budget
        assert word(physical,81).bit_count()*m+int(shared)==budget
    print('PASS observable and group budgets for m=13..1024')
    # On the label-one half, every block must have the same branch as the anchor.
    for m in (13,14,15):
        p=((5 if shared else 9)*m)//len(physical)-1
        good=0
        for x in range(1<<m):
            if all(all(((x>>j)^x)&1==0 for j in range(i,min(m,i+p)))
                   for i in range(1,m,p)): good+=1
        assert good==2
    print('PASS two surviving label-one vertices for m=13,14,15')
def pivot():
    # Conjugate the last coordinate to make the ideal target real.
    # t*tau - xx^dagger is PSD by Gram positivity. Test every principal minor
    # on rational examples, including the zero pivot, and check the ideal.
    def minor(M):
        assert all(M[i][i]>=0 for i in range(3))
        for i,j in combinations(range(3),2):
            assert M[i][i]*M[j][j]>=M[i][j]**2
        a,b,c=M[0];_,d,e=M[1];_,_,f=M[2]
        assert a*d*f+2*b*c*e-a*e*e-b*b*f-c*c*d>=0
    rng=Random(8117)
    for v in ((3,4,5),(5,12,13),(7,24,25)):
        a,h,n=v
        z=(R(1),R(a,n),R(h,n))
        P=[[x*y/2 for x in z] for y in z]
        assert sum(P[i][i] for i in range(3))==1
        assert all(P[1][1]*P[i][j]==P[i][1]*P[1][j] for i in range(3) for j in range(3))
    for run in range(500):
        G=[[rng.randint(-5,5) for l in range(3)] for i in range(3)]
        if run%50==0:G[1]=[0]*3
        s=sum(x*x for row in G for x in row)
        M=[[R(sum(x*y for x,y in zip(u,v)),s) for u in G] for v in G]
        minor([[M[1][1]*M[i][j]-M[i][1]*M[1][j] for i in range(3)] for j in range(3)])
    print('PASS three target pivots and 500 exact Gram tests, including zero pivots')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    check_code([4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127],
               (80,92,109,127),{0,2,3,6,8,12,13,14},True)
    check_code([127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4],
               (127,109,94,92),{1,3,4,7,8,11,12,14},False)
    pivot()
