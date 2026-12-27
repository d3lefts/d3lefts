"""Replay the cover and loss calculations using sets of sites. Standard library only."""
import itertools as it
from collections import Counter
from math import comb
def check(ok):
    if not ok:raise ValueError("failed certificate")
O=frozenset(it.product(range(3),repeat=2))
def sub(n):return [frozenset(a)for a in it.combinations(sorted(O),n)]
eligible=[u for n in range(10)for u in sub(n)
          if any(len({r for r,c in O-u if c==i})>=2 or len({c for r,c in O-u if r==i})>=2 for i in range(3))]
def line(i,j):
    return frozenset(x for x in O if x[i]==j)
rect=[O-line(0,i)-line(1,j)for i,j in sorted(O)]
strips=[O-line(i,j) for i in (0,1) for j in range(3)]
top=[a for a in eligible if len(a)==7]
def demands(k):return [u for u in sub(4+k) if any(r<=u for r in rect)]
def options(u):return {s for s in eligible if u<=s}
def check_cover(k,q,sel,n):
    check(len(set(sel))==n and set(sel)<=set(eligible))
    check(min(sum(a<=b for b in set(sel)) for a in demands(k))>=q)
check(len(eligible)==478 and len(top)==18)
for k in range(6):
    ds=demands(k)
    hist=Counter(len(options(d))for d in ds)
    print('extension',k,'demands',len(ds),'reports per demand -> frequency',dict(sorted(hist.items())))
    if k>=3:check(hist[0]>0)
check(all(len(options(r))==22 for r in rect))
# q<=8. Use up to four whole parallel strip families in each direction.
# q>8. Add q-8 singleton patterns per rectangle.
groups=[[s for s in eligible if a<=s]for a in strips]
check(all(len(g)==4 for g in groups))
for q in range(1,23):
    sel=[s for i,g in enumerate(groups)for s in g[:min(4,q) if i<3 else max(0,min(4,q-4))]]
    for r in rect:
        sel.extend([s for s in eligible if r<=s and sum(a<=s for a in rect)==1][:max(0,q-8)])
    check_cover(0,q,sel,3*min(q,8)+9*max(q-8,0))
check(Counter(sum(r<=s for r in rect)for s in eligible)=={0:328,1:126,3:24})
# k=1.
pentads=demands(1)
H=[r|{x}for r,x in zip(rect,sorted(O))]
W=[u for u in pentads if u not in H]
kind=lambda s:(sum(a<=s for a in H),sum(a<=s for a in W))
hist=Counter(map(kind,eligible))
print('h=1 report types (corner, arm)',sorted(hist.items()))
check(hist=={(0,0):337,(0,1):36,(1,0):9,(1,1):36,(0,2):36,(0,6):6,(1,8):18})
check(all(len(options(a))==7 for a in H))
check(all(kind(s)==(1,8) for s in top))
check(all(kind(s)==(0,6) for s in strips))
check(all(sum(w<=s for s in top)==4 for w in W))
mixed=[s for s in eligible if kind(s)==(1,1)]
check(all(sum(w<=s for s in mixed)==1 for w in W))
byH=[[s for s in mixed if a<=s]for a in H]
check(all(len(g)==4 for g in byH))
g7=[[s for s in top if a<=s]for a in H]
check(all(len(g)==2 for g in g7))
valid=sum(all(any(a<=s for s in sel)for a in W)for sel in it.product(*g7))
check(valid==176)
print("maximal-region optimum menus at extension one",valid)
check_cover(1,1,[s for s in top if len({i for i,j in O-s})==1],9)
for q in range(2,5):check_cover(1,q,top+[s for g in byH for s in g[:q-2]],9*q)
# q=5. A 47-report candidate needs exactly two strip extras. They cannot
# meet arms tied to every corner. For 48, use three parallel strips.
def meets(s,group):
    return any(w<=s and any(w<=b for b in group)for w in W)
check(all(not all(any(meets(s,g)for s in two) for g in byH)for two in it.combinations(strips,2)))
missing=[next(b for b in g if any(w<=b and any(w<=s for s in strips[:3])for w in W))for g in byH]
check_cover(1,5,top+strips[:3]+[s for s in mixed if s not in missing],48)
check_cover(1,6,top+mixed+strips,60)
# q=7. Each rectangle has four arms. Pair each outside row arm
# with one outside column arm. Their union is an eligible six-set.
pairs=[]
for r in rect:
    W0=[w for w in W if r<=w]
    check(len(W0)==4)
    for a,b,c,d in it.permutations(W0):
        if kind(a|b)==(0,2) and kind(c|d)==(0,2):
            pairs.extend((a|b,c|d));break
check_cover(1,7,top+mixed+strips+H+pairs,87)
# k=2. Each private demand is contained in exactly one maximal report
# and itself. At q=1 choose all 18 maxima, at q=2 all 36 private sixes too.
D=demands(2); private=[u for u in D if len(options(u))==2]
check(len(private)==36 and all(sum(x<=s for x in private)==2 for s in top))
check(all(len(set(top)&options(x))==1 for x in private))
check_cover(2,1,top,18);check_cover(2,2,top+private,54)
print('PASS k=0 prices 3q to 8, then 9q-48 to 22')
print('PASS k=1 prices 9,18,27,36,48,60,87')
print('PASS k=2 prices 18,54. Infeasible at extensions 3 through 5.')
