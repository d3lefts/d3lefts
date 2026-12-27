"""Test the finite ratio on all clutters up to five labels, for every admissible demand.
Price by intersection of bit masks. H by dropping one row through all subclutters.
No star assumption is used. Only standard Python, with exact arithmetic."""
from fractions import Fraction
from functools import cache
def solve(n,q):
    rows=[e for e in range(1,1<<n) if e.bit_count()>q]
    menus=sorted(range(1<<n),key=int.bit_count)
    ok={(d,e):sum(1<<j for j,u in enumerate(menus) if (u&e).bit_count()>=d)
                        for d in [q,q+1] for e in rows}
    @cache
    def rec(S,d):
        if not S:return (1<<len(menus))-1,0,0
        A=rec(S[:-1],d)[0]&ok[d,S[-1]]
        p=menus[(A&-A).bit_length()-1].bit_count()
        if not p:return A,0,0
        k=len(S)
        for i in range(len(S)):
            _,w,h=rec(S[:i]+S[i+1:],d)
            if w==p:k=min(k,h)
        return A,p,k
    def visit(S,free):
        if S:yield S
        for i,x in enumerate(free):
            yield from visit(S+(x,),[y for y in free[i+1:] if x&y!=x])
    best=[Fraction(0),Fraction(0)];opt=[];tot=ties=0
    for S in visit((),rows):
        _,p,h=rec(S,q)
        _,v,j=rec(S,q+1)
        ratio=Fraction(h,j);tot+=1
        assert v>p
        if ratio>best[0]:
            best[0]=ratio; opt=(p,h,v,j,S);ties=0
        ties+=ratio==best[0]
        if v==p+1:best[1]=max(best[1],ratio)
    print("N,q",n,q,"families",tot,"ratio",str(best[0]),"one-step",str(best[1]),"ties",ties,"witness",opt)
for n in range(2,6):
    for q in range(1,n):solve(n,q)

