"""Audit exported triangles directly. No import of the generator or topology packages."""
from itertools import combinations
from collections import Counter, defaultdict
from pathlib import Path
import json
from math import prod
cert=Path(__file__).resolve().parents[1]/'certificates'

def tree(V,E):
    reached={min(V)}
    T=[]
    while len(reached)<len(V):
        edge=next((e for e in sorted(E) if len(set(e)&reached)==1),None)
        if not edge:
            raise AssertionError('disconnected')
        T.append(edge)
        reached.update(edge)
    return T

def det(M):
    # Fraction-free integer elimination. All divisions must be exact.
    n=len(M)
    assert all(len(r)==n for r in M)
    a=[list(r) for r in M]
    sign=d=1
    for i in range(n-1):
        k=next((j for j in range(i,n) if a[j][i]),None)
        if k is None:return 0
        if k!=i:
            a[k],a[i]=a[i],a[k]
            sign=-sign
        pivot=a[i][i]
        for p in range(i+1,n):
            col=a[p][i]
            for q in range(i+1,n):
                v=pivot*a[p][q]-col*a[i][q]
                a[p][q],rem=divmod(v,d)
                assert not rem
        d=pivot
    return sign*a[-1][-1]

def examine(name,facets,counts):
    F=sorted(tuple(sorted(f)) for f in facets)
    assert len(set(F))==len(F) and all(len(set(t))==len(t)==3 for t in F)
    V=sorted(set().union(*map(set,F)))
    E=Counter(e for f in F for e in combinations(f,2))
    assert V==list(range(1,len(V)+1))
    assert (len(V),len(E),len(F))==counts
    assert len(V)-len(E)+len(F)==1 and min(E.values())>=2
    T=tree(V,E)
    R=sorted(set(E)-set(T))
    oriented=[{(a,b):1,(a,c):-1,(b,c):1} for a,b,c in F]
    M=[[col.get(e,0) for col in oriented] for e in R]
    d=det(M)
    assert abs(d)==1
    # The links of vertices are graphs. Their connectedness is checked
    # independently of the homology of the full complex.
    cycles={}
    for v in V:
        L=[tuple(x for x in f if x!=v) for f in F if v in f]
        N=set().union(*[set(e) for e in L])
        assert len(tree(N,L))==len(N)-1
        cycles[v]=len(L)-len(N)+1
    assert min(cycles.values())>=1
    print('PASS',name,'f',counts,'edge multiplicities',sorted(Counter(E.values()).items()),
          'minor',len(M),'det',d,'link cycle ranks',sorted(Counter(cycles.values()).items()))
    return V,E,T,d

def verify_labels(facets,edges,labels):
    # Follow an arbitrary symbol through b->c then a->b, compare a->c.
    lab={(a,b):tuple(p) for a,b,p in labels}
    assert len(labels)==len(edges)==len(lab) and set(lab)==set(edges)
    assert all(sorted(p)==[1,2,3,4,5] for p in lab.values())
    for a,b,c in facets:
        for i in range(5):
            if lab[a,b][lab[b,c][i]-1]!=lab[a,c][i]:
                return False
    # Test the actual loop 1->2->3->1, including the reverse last edge.
    img=[lab[1,2][lab[2,3][lab[1,3].index(i)]-1] for i in range(1,6)]
    assert img==[2,1,4,3,5]
    return True

def budget(F,E,N):
    # Direct formula from nonzero link homology. The full complex is
    # acyclic by the unimodular boundary. Every vertex contributes p=2,
    # every edge p=1, every triangle p=0.
    for t in [[a]*N for a in (1,2,3,10,97)]+[
            [1+(j*31+i*i+13*j*i)%23 for i in range(N)] for j in range(31)]+[
            [1 if i==j else 11 for i in range(N)] for j in range(N)]:
        T=sum(t)
        contributions=[T-sum(t[i-1] for i in face)-p for faces,p in
                       [(F,0),(E,1),([tuple([i]) for i in range(1,N+1)],2)]
                       for face in faces]
        assert max(contributions)==T-2-min(t)
    print('PASS',N+36,'weighted link calculations on',N,'vertices')

if __name__=='__main__':
    assert __debug__
    D=[tuple(map(int,word)) for word in (cert/'facets.txt').read_text().split()]
    V,E,T,d=examine('D8',D,(8,24,17))
    assert T==[(1,i) for i in range(2,9)] and d==-1
    budget(D,E,len(V))
    F=[tuple(map(int,line.split())) for line in (cert/'triangles52.txt').read_text().splitlines()]
    V,E,T,d=examine('P52',F,(52,186,135))
    budget(F,E,len(V))
    data=json.loads((cert/'complex52.json').read_text())
    assert data['facets']==[list(f) for f in F]
    labels=data['directed_labels']
    assert verify_labels(F,E,labels)
    # A single changed label must spoil a triangle relation.
    labels[0][2][0],labels[0][2][1]=labels[0][2][1],labels[0][2][0]
    assert not verify_labels(F,E,labels)
    D=D[1:]
    assert min(Counter(e for t in D for e in combinations(t,2)).values())==1
    print('PASS flat permutations on 135 triangles, loop image (12)(34), mutation rejected, exposed ridge control')
