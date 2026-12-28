"""Verify the weighted design rule independently against subset deletion.
This test uses the ideal equality classification as input."""
from itertools import combinations, product
from math import inf
def good(p,S):
    n=len(S)
    if n<=p+1:return False
    if n==p+2:return p==3 and 0 in S
    if n==p+3:return len({abs(t)for t in S if t})>=p-1
    return True
def brute(p,e,X,w):
    best=inf
    for n in range(max(0,p+2+e),len(X)+1):
        for S in combinations(X,n):
            if all(good(p,T)for T in combinations(S,n-e)):
                best=min(best,sum(w[t] for t in S))
    return best
def fast(p,e,X,w):
    r=p+e+(2 if p==3 else 3)
    best=sum(sorted(w.values())[:r+1]) if len(X)>r else inf
    states={(0,0,0):0}
    for t in sorted({abs(x)for x in X}):
        vals=sorted(w[x] for x in {t,-t} if x in w)
        new={}
        for (n,m,z),price in states.items():
            for u in range(min(len(vals),r-n)+1):
                key=(n+u,min(5,m+int(u==2)),z+int(t==0 and u==1))
                new[key]=min(new.get(key,inf),price+sum(vals[:u]))
        states=new
    for (n,m,z),val in states.items():
        if n!=r:continue
        ok=(z==1 and e==0) if p==3 else True if p<=5 else ((not z)or m<=3) if p==6 else m+z<=4
        if ok:best=min(best,val)
    return best
def main():
    count=0
    for p,e in product(range(3,10),range(4)):
        r=p+e+(2 if p==3 else 3)
        for N in [r-1,r,r+1,r+2]:
            for X in [tuple(range(1,N+1)),tuple(range(-N//2,-N//2+N)),tuple((-1)**i*(i//2+1) for i in range(N)),
                      tuple(list(range(-4,5))+list(range(10,10+N)))[:N]]:
                for c in range(3):
                    w={t:([1,(t*t+3*t+4)%17,int(t>0)*5+int(t!=0)][c])for t in X}
                    assert brute(p,e,X,w)==fast(p,e,X,w)
                    count+=1
    print('PASS direct enumeration versus weighted purchase algorithm:',count,'price and erasure trials')
if __name__=='__main__':
    if not __debug__:raise SystemExit('assertions required')
    main()
