"""Validate every row with elementary checks. Usage: python3 validate.py [raw_table_file [d2.in]]
The optional argument is the stderr table list from v4's enumerate.cpp.
This program verifies membership, distinctness and each certificate.
Enumeration completeness depends separately on the two v4 searches.
"""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import csv,sys
if not __debug__: raise SystemExit("Use Python without -O.")
W=list(product(range(3),repeat=5))
C=[{i for i,v in enumerate(W) if (v[j],v[k])==ab}
   for j,k in combinations(range(5),2) for ab in product(range(3),repeat=2)]
def nums(s):return tuple(map(int,s.split()))
sets={};seen=set();sizes=Counter()
with Path(__file__).with_name("matchings.csv").open() as inp:
 for row in csv.DictReader(inp):
    a=int(row['orbit']); S=nums(row['marked_words']); R=nums(row['other_words'])
    ids=nums(row['matching_cells'])
    assert sets.setdefault(a,S)==S and len(set(S+R))==len(S+R)==17
    assert min(S+R)>=0 and max(S+R)<243 and (a,R) not in seen and R==tuple(sorted(R))
    seen.add((a,R));sizes[len(S)]+=1
    assert all(len(set(S)&c)<=1 for c in C)
    assert all(set(S)&c or len(set(R)&c)>=2 for c in C)
    assert len(ids)==10-len(S) and all(0<=i<90 for i in ids)
    used=set()
    for i in ids:
        assert set(S).isdisjoint(C[i])
        pair=C[i]&set(R)
        assert len(pair)==2 and used.isdisjoint(pair)
        used.update(pair)
assert sizes=={4:182,5:2762,6:13476} and len(seen)==16420
print('PASS disjoint two-word traces in all',len(seen),'tables',dict(sizes))
if len(sys.argv)>1:
 with open(sys.argv[1]) as inp:
    rows=[nums(line) for line in inp]
 assert len(rows)==len(seen) and {(-w[-1],tuple(sorted(w[:-1]))) for w in rows}==seen
 print('PASS exact table identification against v4 enumeration')


if len(sys.argv)>2:
 marks={}
 for i,line in enumerate(Path(sys.argv[2]).read_text().splitlines(),1):
    n,*r=nums(line);marks[i]=tuple(sorted(r[:n]))
 assert all(marks[i]==s for i,s in sets.items())
 print('PASS marked representatives agree with d2.in')
