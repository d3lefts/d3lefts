# hD(C^[1]) == max(h_B, deff*hD(C)) ? random CSS pairs B<=F=B^perp, dim F/B=1, and outer C (nonzero, nonzero dual)
import random
random.seed(191)
w=lambda x:bin(x).count('1')
def ech(v):
    b=[]
    for x in v:
        for y in b:x=min(x,x^y)
        if x:b.append(x)
    return b
def span(G):
    S=[0]
    for g in ech(G):S+=[s^g for s in S]
    return S
def dual(G,n):return [u for u in range(1<<n) if all(w(u&g)%2==0 for g in G)]
def order(S):
    r=len(ech(S)) if len(S)<5000 else None
    S=sorted(S,key=w);b=[];o=0;import math
    r=int(math.log2(len(S)))
    for x in S:
        y=x
        for z in b:y=min(y,y^z)
        if y:
            b.append(y);o=max(o,w(x))
            if len(b)==r:break
    return o
def css(n0):
    B=[]
    while 1:
        D=dual(B,n0); r=len(ech(B))
        if n0-2*r==1:return B
        c=[x for x in D if x and w(x)%2==0 and len(ech(B+[x]))>r]
        if not c:return None
        B.append(random.choice(c))
N=0;bad=0;crit=0
for _ in range(100000):
    n0=random.choice([3,5,7]);B=css(n0)
    if B is None:continue
    n=random.randint(2,{3:6,5:3,7:2}[n0]); k=random.randint(1,n-1)
    C=ech([random.randrange(1,1<<n) for _ in range(k)])
    D=dual(C,n)
    if len(D)<2:continue
    F=dual(B,n0);Bs=set(span(B));lo=next(f for f in F if f not in Bs)
    de=min(w(f) for f in F if f not in Bs);hB=order(list(Bs))
    # checks of C^[1]
    ch=[]
    fw=[f for f in F]
    par=lambda f:w(f&lo)%2
    Ds=set(D);acc=[(0,0)]
    for i in range(n):acc=[(a<<n0|f,p<<1|par(f)) for a,p in acc for f in fw]
    ch=[a for a,p in acc if p in Ds]
    h=order(ch);hc=order(D);e=max(hB,de*hc);N+=1
    if hB>de*hc:crit+=1
    if h!=e:bad+=1;print('BAD',n0,B,n,C,h,e)
    if N>=600:break
print('cases',N,'with h_B>deff*hD',crit,'violations',bad)
