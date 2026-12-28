"""Price sensitivity on the cover. Integer cents, all purchases and pairs."""
from itertools import combinations, chain
from collections import Counter
def subsets(x):
    return [frozenset(s) for k in range(len(x)+1) for s in combinations(x,k)]
I=frozenset(range(1,10))
A=frozenset([1,2,3,4,5]); B=frozenset([1,2,6,7,8])
rows=[A,B]+[I-S for S in subsets(I) if len(S)==3 and S&A and S&B]
allsets=subsets(I)
valid=[{S for S in allsets if len(S&E)>=5} for E in rows]
true=set.intersection(*valid)
assert true=={I,A|B}
# Every six-set passes every eight-set. Each private omission fails just one copper row.
for j in (A-B)|(B-A):
    assert [r for r,V in enumerate(valid) if (I-{j}) not in V]==[0 if j in A else 1]
print('Purchases, rows, pairs:',len(allsets),len(rows),len(list(combinations(rows,2))))
pairs={(i,j):valid[i]&valid[j] for i,j in combinations(range(len(rows)),2)}
unit=[p for p,Q in pairs.items() if min(map(len,Q))==8]
assert len(unit)==19
for p in unit:
    i,j=p
    if p==(0,1):
        assert pairs[p]==true
        continue
    assert i<2 and j>=2 and len(rows[i]&rows[j])==2
    assert pairs[p]-true=={I-{k} for k in rows[1-i]-rows[i]}
print('19 unit-optimal pairs. False acceptances for each mixed pair exactly the three private omissions.')
def price(w):
    val={S:sum(w[i-1] for i in S) for S in allsets}
    opt=sum(w[:-1]);assert min(val[S] for S in true)==opt
    cost=lambda Q:min(val[S] for S in Q)
    assert all(cost(V)<opt for V in valid)
    hist=Counter(cost(Q) for Q in pairs.values())
    for i,j in unit[1:]:
        assert opt-cost(pairs[i,j])==max(0,max(w[k-1] for k in rows[1-i]-rows[i])-w[-1])
    collapse=w[-1]<min(max(w[j-1] for j in A-B),max(w[j-1] for j in B-A))
    assert (hist[opt]==1)==collapse
    return opt,hist
for last in (100,99,1,101):
    opt,H=price([100]*8+[last])
    assert H[opt]==(1 if last<100 else 19)
    if last==99: assert opt==800 and H[799]==18 and H[800]==1
    print('price 9 in cents',last,'true',opt,'number of exact pairs',H[opt], 'all pair costs',sorted(H.items()))
for i in range(1,10):
    v=[100]*9;v[i-1]-=1
    assert price(v)[1][sum(v[:8])]==(1 if i==9 else 19)
print('All nine single-cent discounts checked. Only discounting 9 reduces the count.')
for w in [[2,1,4,1,5,8,2,3, t] for t in (1,4,5,6,8,18)]:
    opt,H=price(w)
    print('w',w,'optimum',opt,'exact pairs',H[opt])
