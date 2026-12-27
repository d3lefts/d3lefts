"""Direct computational-basis test, separate from both spectator-basis checks.

Build the full sparse 512 by 512 difference. Take partial traces by matching
individual bra and ket bits. Apply the doubled Kraus matrices to each matrix
unit and score the output directly. All sums use exact Python integers.
"""
from pathlib import Path
import itertools, csv, json
from collections import defaultdict
p=Path(__file__).resolve().parent.parent
d=json.loads((p/'check/thresholds.json').read_text())
def check(v):
    if not v: raise ValueError('invalid direct trace or score')
table=list(csv.reader((p/'evidence/separating_sets.csv').read_text().splitlines()))
def sites(m):return ''.join(str(k+1)for k in range(9)if m>>k&1)
targets=set()
for m in range(512):
    excluded={i for i in range(9)if m>>i&1==0}
    if len(excluded)==len({i//3 for i in excluded})==len({i%3 for i in excluded})==3:
        targets.add(m)
regs=[m for m in range(512)if all((b&m)!=b for b in targets)]
check(len(regs)==478 and len(targets)==6)
def test(first,second,reverse,row):
    def relabel(m):
        return int(format(m,'09b')[::-1],2) if reverse else m
    # U implements a monomial Pauli tensor by row permutation and quarter turns.
    K=defaultdict(int)
    for m,a,b,g in d['lower']['terms']:
        for x in range(512):
            phase=0; y=x^relabel(m)
            for bit,v in [(first,a),(second,b)]:
                if v==1 or v==2: y^=bit
                if v==2: phase+=1
                if (v==2 or v==3) and x&bit: phase+=2
            K[(y,x,phase%2)]+=g*(-1 if phase%4>=2 else 1)
    entries=[(i,j,h,c) for (i,j,h),c in K.items() if c]
    check(all(K[j,i,h]==c*(-1 if h else 1)for i,j,h,c in entries))
    check(all(sum(c for i,j,h,c in entries if i==j and h==r)==0 for r in [0,1]))
    hit=set()
    for reg in regs:
        remove=511^reg
        partial=defaultdict(int)
        for i,j,h,c in entries:
            if i&remove==j&remove:partial[i&reg,j&reg,h]+=c
        if any(partial.values()):hit.add(reg)
    check({sites(m)for m in hit}==set(table[row][4].split()))
    check(len(hit)==23)
    if reverse:
        check({sites(m)for m in hit.intersection(d['menus']['7'])}==
              set('1234679 1345679 123489 1234789 1235789 1236789 1346789'.split()))
    def evolve(x):
        # tuple of branch, output word, real numerator, imaginary numerator
        if x&first:
            if x&second:return [(1,x^first^second,2,0)]
            return [(0,x,2,0)]
        return [(0,x,1,1),(0,x^second,1,-1)]
    val=[0,0]
    for i,j,h,c in entries:
        for a,x,u,v in evolve(i):
            for b,y,l,r in evolve(j):
                if a==b and x^y in targets:
                    re=u*l+v*r;im=v*l-u*r
                    if h:re,im=-im,re
                    val[0]+=c*re;val[1]+=c*im
    check([3*i for i in val]==[3246348288,0]) # 72 / (4 times 6)
    print('PASS ports',table[row][1],'full 512-dimensional difference, 478 partial traces, 23 separating reports, scaled score',3*val[0])
test(1,16,False,10)
test(256,16,True,45)
print('PASS worked menu. The seven named deletions are precisely the separating purchases for the reversed pair.')

