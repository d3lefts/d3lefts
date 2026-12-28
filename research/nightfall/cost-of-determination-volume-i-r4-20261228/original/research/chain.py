"""Exact finite induction certificates for the glued triple systems.
Uses no floating point. Infinity is absorbing under addition.
The second implementation in chain_absolute.py never quotients cost vectors.
"""
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from math import inf,comb
E=((0,1,4),(1,2,5),(1,3,6),(1,9,10),(2,4,8),(2,6,9),(3,5,7),(3,8,9),(6,7,8))
seed=(0,49,75,83,98,101,117,119,121,159,269)
add=lambda x:101+F(18,269)*x
a=tuple(map(int,Path(__file__).with_name("points.txt").read_text().strip().split(',')))
assert len(a)==len(set(a))==30 and tuple(sorted(a))==a
layers=[seed]
for i in range(2):layers.append(tuple(map(add,layers[-1])))
idx=lambda x:a.index(x*269**2)
assert {idx(x) for x in [-269]+sum(map(list,layers),[])}==set(range(30))
for x,y in zip(layers,layers[1:]):
    assert set(x)&set(y)=={x[5],x[7]}=={y[0],y[10]}
assert set(layers[0]).isdisjoint(layers[2])
edges={tuple(idx(row[i]) for i in e) for row in layers for e in E}|{(0,1,29)}
assert len(edges)==28
assert edges=={(i,j,k) for i,j,k in combinations(range(30),3) if a[i]+a[k]==2*a[j]}
assert len({x+y for x,y in combinations(a,2)})==435
assert min(len({y-x for x,y in combinations(w,2)}) for w in combinations(a,4))==5
print('30 integers, 435 distinct strict sums, 27405 quadruples, 28 progressions')
def local(q):
    # All 2048 purchases and all sublists that each accepts.
    T=[[inf]*16 for _ in range(512)]
    for u in range(2048):
        left=((u>>10)&1)*2+(u&1)
        right=((u>>7)&1)*2+((u>>5)&1)
        cell=4*left+right
        cost=u.bit_count()-right.bit_count()
        m=sum(2**k for k,e in enumerate(E) if sum(u>>i&1 for i in e)>=q)
        f=m
        while True:
            T[f][cell]=min(T[f][cell],cost)
            if not f:break
            f=(f-1)&m
    return T
def norm(v):
    return tuple(x-v[3] for x in v)
def graph(q):
    T=local(q)
    r=[max(q-a.bit_count(),0) if a.bit_count()>=q-1 else inf for a in range(4)]
    start={(0,0,0,0):(0,0,1),norm(r):(r[3],-1,1)}
    stack=list(start)
    edges={}
    while stack:
        x=stack.pop()
        if x in edges: continue
        adj={}
        for f,M in enumerate(T):
            v=[min(x[i]+M[4*i+j] for i in range(4)) for j in range(4)]
            y=norm(v)
            step=v[3],-f.bit_count()
            if y not in adj or step>adj[y][:2]:adj[y]=(*step,1)
            elif step==adj[y][:2]:adj[y]=(*step,adj[y][2]+1)
        edges[x]=adj
        stack.extend(y for y in adj if y not in edges)
    return start,edges
def rowtimes(r,M):
    return tuple(sum(x*y for x,y in zip(r,col)) for col in zip(*M))
def check(q):
    v,G=graph(q)
    keys=sorted(G)
    assert len(G)==(10,13,4)[q-1]
    profiles={};T={};opt={}
    def terminal(s):return min(w+i.bit_count() for i,w in enumerate(s))
    counts3=[1,11,199,3507]
    for k in range(4,11):counts3.append(17*counts3[-1]+12*counts3[-2]-9*counts3[-3]-6*counts3[-4])
    for m in range(1,11):
        w={};W=[[0]*len(G) for _ in keys]
        for s,(c,h,n) in v.items():
            for t,(a,b,u) in G[s].items():
                gain=c+a,h+b
                i,j=keys.index(t),keys.index(s)
                if t not in w or gain>w[t][:2]:
                    W[i]=[0]*len(G);w[t]=(*gain,0)
                if gain==w[t][:2]:
                    W[i][j]=u;w[t]=(*gain,w[t][2]+n*u)
        v=w
        T[m]=W
        C,H=max((c+terminal(t),h) for t,(c,h,n) in v.items())
        best=[t for t,(c,h,n) in v.items() if (c+terminal(t),h)==(C,H)]
        assert len(best)==1
        opt[m]=keys.index(best[0])
        j,r=divmod(m,3)
        expected=[(4*m+1,9*m+1,1),(2+6*m+j,1+5*m+5*j,4**j*comb(2*j+r,r)),(9*m+3,4*m+1,counts3[m])][q-1]
        values=C,-H,v[best[0]][2]
        assert values==expected
        if m<=3:print('demand',q,'blocks',m,'price, length, count',*values)
        profiles[m]={t:(c-C,h-H) for t,(c,h,n) in v.items()}
    start,period=(2,1) if q==1 else (3,3) if q==2 else (1,1)
    assert set(profiles[start])==set(keys)
    assert profiles[start]==profiles[start+period]
    print('states',len(keys),'profile repeats at',start,start+period)
    if q==2:
        # Multiply terminal selectors on the right by each winning transition.
        L=[]
        for r in range(3):
            t=tuple(int(i==opt[3+r]) for i in range(13))
            for step in range(3+r,3,-1):t=rowtimes(t,T[step])
            L.append(t)
        # The displayed matrix has no nonzero entries outside columns 7, 9, 10.
        expected = ({9:1}, {8:2,9:1}, {6:2,8:4,9:1})
        assert L==[tuple(row.get(i,0) for i in range(13)) for row in expected]
        print('Demand two: all 39 selector entries, including the 30 outside columns 7, 9, 10, verified')
        for r,coefs in enumerate([[4,0,0],[8,4,0],[12,8,4]]):
            z=L[r]
            for step in [6,5,4]:z=rowtimes(z,T[step])
            assert z==rowtimes(coefs,L)
    if q==3:
        assert T[2]==[[2,1,1,4],[3,1,2,6],[4,2,3,7],[8,3,4,11]]
        # Cayley-Hamilton via integer matrix multiplication on each row.
        for i in range(4):
            rows=[tuple(int(i==j) for j in range(4))]
            for _ in range(4):rows.append(rowtimes(rows[-1],T[2]))
            assert rowtimes((6,9,-12,-17,1),rows)==(0,0,0,0)
if __name__=='__main__':
    for q in (1,2,3):check(q)
