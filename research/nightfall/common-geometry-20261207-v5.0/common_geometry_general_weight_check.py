"""Second exact map enumerator: fixed vertex rotations, variable external darts/pairing.
Checks the complete L=2 single-boundary sum at both genera (0,1), and a
multi-boundary L=1 relation. Independent representation of finite graphs from
common_geometry_connected_check.py (which fixes pairing and varies rotations).
"""
from itertools import permutations, product
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from collections import Counter

@lru_cache(None)
def h(xs):
    # h=-x^-3, via monomial reciprocal divided-difference formula.
    a=[Q(1,x) for x in xs]
    return (-1)**len(a)*prod(a)*sum(a[i]*a[j] for i in range(len(a)) for j in range(i,len(a)))

def P(x,y):return -1/h(tuple(sorted((x,y))))
def cycles(p):
    rem=set(range(len(p)));out=[]
    while rem:
        a=min(rem);f=[]
        while a in rem:rem.remove(a);f.append(a);a=p[a]
        out.append(f)
    return out

def profiles(total,v,lo=3):
    if v==0:
        if total==0:yield ()
        return
    for k in range(lo,total//v+1):
        for z in profiles(total-k,v-1,k):yield (k,)+z

def pairings(xs):
    if not xs:yield ();return
    x=xs[0]
    for j in range(1,len(xs)):
        for p in pairings(xs[1:j]+xs[j+1:]):yield ((x,xs[j]),)+p

def canonical(s,a,marks):
    order=[marks[0]];num={order[0]:0};label={i:j for j,i in enumerate(marks)}
    for i in order:
        for j in (s[i],a[i]):
            if j not in num:num[j]=len(order);order.append(j)
    if len(order)!=len(s):return None
    return tuple((num[s[i]],num[a[i]],label.get(i,-1)) for i in order)

@lru_cache(None)
def maps(L,lists):
    n=sum(map(len,lists));out=[];seen=set()
    for E in range(L,3*L+n-2):
        V=E-L+1;m=2*E+n
        for sizes in profiles(m,V):
            s=[];o=0
            for z in sizes:s.extend(range(o+1,o+z));s.append(o);o+=z
            vs=cycles(s)
            for marks in permutations(range(m),n):
                label={i:j for j,i in enumerate(marks)};rest=tuple(i for i in range(m) if i not in label)
                for pairing in pairings(rest):
                    a=list(range(m))
                    for i,j in pairing:a[i]=j;a[j]=i
                    key=canonical(s,a,marks)
                    if key is None or key in seen:continue
                    fs=cycles([s[a[i]] for i in range(m)])
                    g=(L+1-len(fs))//2
                    assert g>=0 and 2*g==L+1-len(fs)
                    bf=[];un=[]
                    for f in fs:
                        seq=[label[i] for i in f if i in label]
                        if not seq:un.append(f);continue
                        k=seq.index(min(seq));seq=tuple(seq[k:]+seq[:k]);q=f.index(marks[seq[0]]);f=f[q:]+f[:q]
                        bf.append((seq,f))
                    if tuple(sorted(z for z,f in bf))!=tuple(sorted(lists)):continue
                    seen.add(key);out.append((g,vs,pairing,bf,un,label))
    return out

def amp(G,lab,N):
    g,vs,ed,bf,un,marks=G;val={}
    for seq,f in bf:
        prev=seq[-1]
        for i in f:
            val[i]=lab[prev]
            if i in marks:prev=marks[i]
    a=Q(0)
    for ks in product(range(1,N+1),repeat=len(un)):
        for f,k in zip(un,ks):
            for i in f:val[i]=k
        a+=prod(h(tuple(sorted(val[i] for i in v))) for v in vs)*prod(P(val[i],val[j]) for i,j in ed)
    return a

def dress(lists,lab): return prod(-P(lab[seq[j-1]],lab[mark]) for seq in lists for j,mark in enumerate(seq))

@lru_cache(None)
def A(L,lists,lab,N,g):
    return sum(amp(z,lab,N) for z in maps(L,lists) if z[0]==g)

def main():
    configs=[(2,((0,),),((0,1),),1),(1,((0,),(1,)),((0,2),(1,)),2)]
    total=0
    for L,parents,children,new in configs:
        ps=maps(L,parents);cs=maps(L,children)
        print('L',L,'parent/child boundary lists',parents,children,'counts by genus',dict(Counter(z[0] for z in ps)),dict(Counter(z[0] for z in cs)))
        for g in sorted({z[0] for z in ps+cs}):
            for N in (2,3):
                for lab in product(range(1,N+1),repeat=new+1):
                    x,y=lab[0],lab[-1]
                    ax=A(L,parents,lab[:-1],N,g);ay=A(L,parents,(y,)+lab[1:-1],N,g)
                    child=A(L,children,lab,N,g)
                    T=P(y,y)*h(tuple(sorted((x,y,y))))*ay+P(x,x)*h(tuple(sorted((x,x,y))))*ax
                    assert ax-ay==(x-y)*(child-T),(L,g,N,lab,ax,ay,child,T)
                    assert dress(parents,lab[:-1])*ax-dress(parents,(y,)+lab[1:-1])*ay==(h((x,))-h((y,)))*dress(children,lab)*child
                    total+=1
    print('exact complete-map all-genus/multi-boundary corrected and dressed parameter cases:',total)
if __name__=='__main__':main()
