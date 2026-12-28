"""Check the seven-node tables by the search-side moment equations over Z.
A separate direct verifier, verify_lifts.py, is the primary proof checker.
"""
from discovery.forms import tensors, mulmon
from collections import Counter, defaultdict
from pathlib import Path
import sys
def check(key):
    A=defaultdict(list)
    p=Path('lifts')/(key+'.txt')
    for line in p.read_text().splitlines():
        i,m,v=line.split()
        A[tuple(map(int,i))].append((tuple(map(int,m)) if m!='-' else (),int(v)))
    assert [i for i in A if max(i)<3]==[tuple(map(int,key))]
    assert len(A[tuple(map(int,key))])==1
    count=0
    for ix,r in tensors(len(key),2):
        u=Counter()
        for (I,M),v in r.items():
            for J,w in A[I]:u[mulmon(M,J)]+=v*w
        assert all(x==0 for x in u.values()),ix
        count+=1
    print('integer moments',key,count)
if __name__=='__main__':
    for k in sys.argv[1:] or ('00112','00122','01122','111222','000222'):check(k)
