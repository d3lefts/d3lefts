#!/usr/bin/env python3
"""Construct exact channel words and check their Heisenberg action by support and on all local Pauli types."""
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction as F
import csv,sys,io

N=9
FULL=(1<<N)-1
def mask(ii):
    return sum(1<<i for i in ii)
def sixes_by_deletion():
    return {FULL ^ mask(3*i+j for i,j in enumerate(p)) for p in permutations(range(3))}
def sixes_by_degrees():
    return {m for m in range(512) if all((m & u).bit_count()==2 for u in (7,56,448,73,146,292))}
def word(keep):
    # R sends slot i to i+1 mod N. E replaces the state of slot 0 by I/2.
    return ''.join(('' if keep & (1<<(-j%N)) else 'E')+'R' for j in range(N))
def back(w,output_support):
    # Reverse adjoint actions on a Pauli string.
    s=output_support
    for a in w[::-1]:
        if a=='E':
            if s & 1:return None
        else:
            assert a=='R'
            s=(s>>1)|((s & 1)<<(N-1))
    return s
def label_run(w):
    # Forward wire calculation. A live wire remembers the incoming tensor factor.
    state=list(range(N))
    for a in w:
        if a=='E':state[0]=None
        if a=='R':state=state[-1:]+state[:-1]
    return state
def four_table():
    # Exact complex pairs for I, X, Y, Z flattened by row. Depolarization kills traceless modes.
    bases=[[(1,0),(0,0),(0,0),(1,0)],[(0,0),(1,0),(1,0),(0,0)],
           [(0,0),(0,-1),(0,1),(0,0)],[(1,0),(0,0),(0,0),(-1,0)]]
    for j,v in enumerate(bases):
        half=tuple(F(a+b,2) for a,b in zip(v[0],v[-1]))
        assert [half,(0,0),(0,0),half]==(v if not j else [(0,0)]*4)
def check():
    forbidden=sixes_by_deletion()
    assert sixes_by_degrees()==forbidden and len(forbidden)==6
    four_table()
    strips={mask(i for i in range(N) if i//3!=r) for r in range(3)} | {mask(i for i in range(N) if i%3!=c) for c in range(3)}
    csv_out=io.StringIO()
    wr=csv.writer(csv_out,lineterminator='\n')
    wr.writerow(['mask','kept_slots','word_in_execution_order','resets','pair_of_full_rows_or_columns'])
    count=0
    good=[]
    by_size=Counter()
    for k in range(512):
        w=word(k)
        assert w.count('R')==9 and w.count('E')==9-k.bit_count()
        assert label_run(w)==[i if k>>i&1 else None for i in range(9)]
        for a in range(512):
            assert back(w,a)==(a if (a&k)==a else None)
            count+=3**a.bit_count()
        if any((k&t)==t for t in forbidden):continue
        good.append(k)
        by_size[k.bit_count()]+=1
        wr.writerow([k,' '.join(str(i) for i in range(N) if k>>i&1),w,w.count('E'),int(k in strips)])
    assert count==512*4**9 and len(good)==478 and strips<=set(good)
    assert by_size=={0:1,1:9,2:36,3:84,4:126,5:126,6:78,7:18}
    assert all((a & b)!=a and (a & b)!=b for a,b in combinations(strips,2))
    path=Path(__file__).with_name('square_words.csv')
    raw=csv_out.getvalue().encode()
    if '--write' in sys.argv:path.write_bytes(raw)
    assert path.read_bytes()==raw
    print('PASS slots 0 to 8, all 512 marginals, 478 eligible words, six incomparable strips')
    print('PASS',512**2,'adjoint support cases representing',count,'Pauli cases by multiplicity')
    print('PASS eligible sizes',sorted(by_size.items()))
    for k in sorted(strips):print('strip',k,word(k))
if __name__=='__main__':check()

