# Exact (integer/GF(2)) recheck of the worst phase order for the cyclic Hamming [7,4,3] code.
from itertools import combinations
def rk(v):
    b=[]
    for x in v:
        for u in b:x=min(x,x^u)
        if x:b.append(x)
    return len(b)
def run(name,gen,n):
    C={0}
    for g in gen:C|={c^g for c in C}
    r=rk(C);wt=lambda x:bin(x).count('1');d=min(wt(c) for c in C if c)
    D=[u for u in range(1<<n) if all(wt(u&g)%2==0 for g in gen)]
    least=lambda els,dim:next(k for k in range(n+1) if rk([e for e,w in els if w<=k])==dim)
    hD=least([(u,wt(u)) for u in D],n-r)
    unif=least([(c|u<<n,wt(c|u)) for c in C for u in D],n)
    hyp2=all(c&m for m in C if wt(m)==d for c in C if c)
    # g is transported by window S if supp(g) in S and no nonzero codeword vanishes on S
    tr=[]
    for g in C:
        if g:
            k=next((k for k in range(n+1) for S in combinations(range(n),k) for s in [sum(1<<i for i in S)] if g&~s==0 and all(c&s for c in C if c)),n+1)
            tr.append((g,k))
    h=least(tr,r)
    print(name,dict(n=n,r=r,d=d,h_D=hD,max_hD_d=max(hD,d),hyp2=hyp2,uniform_order=unif,upper_all_phases=max(hD,h)))
run('Hamming[7,4,3]',[0b1011<<i for i in range(4)],7)
run('Even[3,2,2]',[3,6],3)
run('RM(1,3)',[255,0xAA,0xCC,0xF0],8)
