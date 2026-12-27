"""Generalized parity, anchor tests, row certificates and the three-sector example."""
from itertools import combinations, product
from operator import xor
from functools import reduce
from pathlib import Path
import re

def check_lists(L, n):
    assert len(L)%2==1 and not reduce(xor,(v for g,v in L))
    A = [reduce(xor,(v for g,v in L if (g>>j)&1),0) for j in range(n)]
    for i,j in product(range(n), repeat=2):
        assert (A[i]>>j)&1 == ((A[j]>>i)&1 if i!=j else 0)

def parity():
    left = [(1,2),(2,1),(0,3)]
    right = [(5,2),(6,1),(4,3),(7,4),(7,4)]
    check_lists(left,2)
    check_lists(right,3)
    # Linear forms on the 15 free entries of a symmetric matrix.
    entries = [(i,j) for i in range(5) for j in range(i,5)]
    def form(g,v):
        return sum(( ((g>>i)&(v>>j)&1) ^ (int(i!=j)&(g>>j)&(v>>i)) )<<k
                   for k,(i,j) in enumerate(entries))
    def pairs(L):
        return [(form(a+(b<<2),u),form(a+(b<<2),v<<2))
                for (a,u),(b,v) in product(L,right)]
    ok, bad = pairs(left),pairs([(1,3)]+left[1:])
    even_mutations = 0
    for z in range(1<<15):
        count = lambda data:sum((z&A).bit_count()%2==0 and (z&B).bit_count()%2==0
                                for A,B in data)
        assert count(ok)%2
        even_mutations += count(bad)%2==0
    assert even_mutations>0
    print("symmetric matrices, negative controls with even count",1<<15,even_mutations)

def f(x):
    a,b,c,d,e,q,t = ((x>>i)&1 for i in range(7))
    return (b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2

def support_checks():
    # Read the relation rows and swap table from the typeset source itself.
    src = Path(__file__).resolve().parents[1]/"src"
    text = (src/'certificates.tex').read_text()
    rows = re.findall(r'^[1-8]& \$([\d,]+)\$ & \$([\d,]+)\$',text,re.M)
    text = (src/'uniform.tex').read_text()
    swap = re.findall(r'^\$[DE]\$ & \$([\d,]+)\$ & \$([\d,]+)\$',text,re.M)
    swap=swap[:2]
    assert len(rows)==8 and len(swap)==2
    for j,cols in enumerate([
        [4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64],
        [127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4]]):
        seen = [{18},{14}][j]
        for row in rows:
            R = set(map(int,row[j].split(',')))
            assert R & seen and R-seen
            assert not reduce(xor,(cols[t-1] for t in R))
            assert all(reduce(xor,(cols[t-1] for t in subset))
                       for size in range(1,len(R)) for subset in combinations(R,size))
            seen.update(R)
        assert seen==set(range(1,len(cols)+1))
        read, negative = [list(map(int,L.split(','))) for L in swap[j]]
        assert len(read)==4 and set(read)<=set(cols)
        for x in range(64):
            value = sum((((x+64)&y).bit_count()%2)<<i for i,y in enumerate(read))
            assert (value in negative)==(f(x+64)^f(x^17))
        print(len(cols),"sites, minimal rows",len(rows),"four-site sign checks",64)

def graphs():
    for words in combinations(range(4),3):
        edges = [(i,j) for i,j in combinations(words,2) if (i^j).bit_count()==1]
        assert len(edges)==2 and {v for e in edges for v in e}==set(words)
        assert all(len({w & bit for w in words})>1 for bit in [1,2])
    print("binary word triples with a three-level label and (K,Q)=(2,3)",4)
parity()
support_checks()
graphs()
