"""Cross-check a bundled realisation using squared entries of an ambient matrix.
Derive the test space of each surviving bundle before comparing to demand.
Integers in W are unscaled variances (8/hbar^2 times the variance).
"""
from itertools import combinations,chain,product
from sympy import symbols,expand
a,b,r=symbols('a b r')
diag=a*r**(-2)-1
sq=b*r**(-4)-2*a*r**(-2)+1
leak=sq-diag**2
assert expand(leak-(b-a**2)*r**(-4))==0
assert expand(diag**2+2*leak-((2*b-a**2)*r**(-4)-2*a*r**(-2)+1))==0
print('packet scaling identity including off-span leakage passed')
V=frozenset(range(1,10))
R=[frozenset([1,2,3,4,5]),frozenset([1,2,6,7,8])]
R+= [V-set(f) for f in combinations(V,3) if all(set(f)&c for c in R)]
# The list comprehension sees precisely the two original rows until it completes.
assert len(R)==len(set(R))==78
def subsets(S):
    return [frozenset(t) for k in range(len(S)+1) for t in combinations(S,k)]
S=subsets(V)
bundles={i:{j for j,row in enumerate(R) if i in row} for i in V}
def compute(mixed):
    entries={}
    for i in range(len(R)):
        a,b=(1+i%3,1+i%4) if mixed else (3,4)
        entries[i,i]=a
        entries[78+i,i]=b
        entries[i,78+i]=b
    price={}
    for s in S:
        forced=set().union(*(bundles[i] for i in s))
        # Set every unconstrained entry of the symmetric matrix to zero.
        price[s]=sum(z*z for (i,j),z in entries.items() if i in forced or j in forced)
    if not mixed: assert price[V]==78*(9+2*16)
    for demand in [1,5]:
        feasible=[]
        count=0
        for s in S:
            damaged=[price[s-d] for d in subsets(s) if len(d)<demand]
            count+=len(damaged)
            if min(damaged)>price[V]-1:
                feasible.append(s)
        by_rows=[s for s in S if all(len(s&c)>=demand for c in R)]
        assert feasible==by_rows
        cost=min(map(len,feasible))
        assert cost==(4 if demand==1 else 8)
        # One constraint proofs at demand 5 force only five labels.
        # At demand 1 each omitted row has a private failing triple.
        if demand==1:
            for row in R:
                assert any(len(s)==3 and [c for c in R if not c&s]==[row] for s in S)
        else:
            assert all(len(row)>=5 for row in R)
            assert min(len(s) for s in S if R[0]<=s and R[1]<=s)==8
        print('mixed',mixed,'q',demand,'total',price[V],'purchases',len(S),
              'damaged menus',count,'accepted',len(feasible),'cost',cost)
compute(False)
compute(True)
# On three orthonormal labels, every single-entry exposure has zero third difference.
T=subsets({0,1,2})
def delta(f):
    return sum((-1)**(3-len(t))*f(t) for t in T)
assert all(delta(lambda t:int(i in t or j in t))==0 for i,j in product(range(4),repeat=2))
assert delta(lambda t:int(bool(t)))==1
print('orthonormal single-mode obstruction confirmed')

