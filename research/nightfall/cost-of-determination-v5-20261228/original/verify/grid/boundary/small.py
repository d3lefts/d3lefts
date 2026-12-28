"""Finite reductions for the slice lemmas. Python 3.10 or newer."""
from itertools import combinations, permutations, product
from functools import cache
from pathlib import Path
abc=range(3)
X=list(product(abc,repeat=5))
def norm(P):
    def ren(col):
        a=list(dict.fromkeys(col))
        return tuple(a.index(v) for v in col)
    return tuple(zip(*sorted(ren(c) for c in zip(*P))))
def agree(v,w):
    return sum(a==b for a,b in zip(v,w))
@cache
def gen(s):
    if s==1:return [(X[0],)]
    return sorted({min(norm(p) for p in permutations(V+(w,)))
                   for V in gen(s-1) for w in X if all(agree(v,w)<=1 for v in V)})
def mask(S):return sum(1<<w for w in S)
pairs=list(combinations(range(5),2))
D=[mask(9*k+3*w[i]+w[j] for k,(i,j) in enumerate(pairs)) for w in X]
N=[mask(t for t in range(243) if d&D[t]) for d in D]
U=(1<<243)-1
def check_independence():
    sizes=[len(gen(i)) for i in range(1,8)]
    assert sizes==[1,2,5,2,1,1,0],sizes
    print("Separated anchors, sizes 1 through 7:",*sizes)
    a=gen(5)[0]
    outside=[sum(agree(v,w)>=2 for v in a) for w in X if w not in a]
    assert 1 not in outside and outside.count(0)==1
    inp=Path(__file__).with_name('d2.in')
    expected=[[X.index(v) for v in V] for i in range(1,7) for V in gen(i)]
    lines=inp.read_text().splitlines()
    assert len(lines)==len(expected)
    for line,A in zip(lines,expected):
        s,*v=map(int,line.split())
        assert s==len(A) and v[:s]==A and len(v)==90-9*s
        assert all(0<=w<=20000 for w in v[s:])
    print("All 12 seeds checked, including the five-anchor extension test")
def find_block(k,cap):
    # The first row of each group acts as its fixed anchor. All anchors
    # are initially in the once mask. Blocks can have any internal graph.
    def rec(i,need,avail,other,once,twice):
        if not need:
            if i+1==len(k):return True
            return rec(i+1,k[i+1]-1,other&ok[i+1],other,once,twice)
        while avail.bit_count()>=need:
            b=avail&-avail;avail-=b
            v=b.bit_length()-1;d=D[v]
            if cap and d&twice: continue
            if rec(i,need-1,avail,other&~N[v],once|d,twice|(d&once)):return True
        return False
    for G in gen(len(k)):
        for V in permutations([X.index(v) for v in G]):
            ok=[]
            for v in V:
                m=U&~mask(V)
                for u in V:
                    if u!=v:m &= ~N[u]
                ok.append(m)
            if rec(0,k[0]-1,ok[0],U,sum(D[v] for v in V),0):return V
    return None
def three_cells(rows,left):
    if not rows:return True
    if not left:return False
    d=rows[0]
    while d:
        cell=d&-d;d-=cell
        if three_cells([v for v in rows if not cell&v],left-1):return True
    return False
def check_cover():
    tested=0
    for G in gen(3):
        B=[D[w] for w,x in enumerate(X) if all(agree(x,y)<=1 for y in G)]
        for C in combinations(B,7):
            assert three_cells(C,3)
            tested+=1
    assert tested==792
    print("Every seven opposite three singletons covered by three cells:",tested)

    for n,g in [(10,4),(12,4),(13,3)]:
        for k in combinations_rep(n,g):
            cap=n!=10 or k[-1]==7
            sol=find_block(k,cap)
            assert sol is None,(k,sol)
            print("No separated groups",k,"cell cap",2 if cap else "none")
def combinations_rep(n,g,a=1):
    if not g:
        if n==0:yield ()
        return
    for b in range(a,1+n//g,2):
        for p in combinations_rep(n-b,g-1,b):yield (b,)+p
def check_cross():
    F=list(product(abc,repeat=4))
    def complete(W):return bool(W) and all(len(set(c))==3 for c in zip(*W))
    def compatible(V):return [w for w in F if all(agree(w,v)<=1 for v in V)]
    n=r=0
    for V in product(*[[v for v in F if v[i]==0 and v.count(0)==1] for i in range(4)]):
        n+=1
        A=compatible(V)
        if not complete(A):continue
        r+=1
        # Any symbol present in a unique compatible row forces that row.
        must={(0,)*4}
        for i,t in product(range(4),abc):
            M=[a for a in A if a[i]==t]
            if len(M)==1:must.add(M[0])
        assert not complete(compatible(must))
    assert (n,r)==(4096,16)
    print("Bridge seeds:",n,"with full candidate alphabet:",r,"survivors: 0")
if __name__=="__main__":
    check_independence(); check_cross(); check_cover()

