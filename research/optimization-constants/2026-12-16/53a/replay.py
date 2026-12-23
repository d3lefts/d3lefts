from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations
from math import comb,prod

assert 2*2+3+6*2==19
assert 79-(8+10+5*4)>24 and 79-8>max(48,56)
assert 8+2+5*9+6*3==73
assert max(8+2+9*(j-1)+8*(7-j)+16+1 for j in range(1,6))==79
assert max(8+2+45+3*(t-1)+5+2*(7-t)+1 for t in range(1,7))==78
assert 6*2+3==15 and 4+15==19 and 7-6==1 and 7+2==9
assert [comb(13-k,7-k)%7 for k in range(8)]==[1,0,0,0,0,0,0,1]
ds=[None,19,29]
for L,s in [(10,39)]*4+[(9,79),(8,87),(8,87)]:
    ds.append(max(ds[-1]+L,s-1))
assert ds[3:]==[39,49,59,69,78,86,94]
assert all(ds[k]<=7*k+31 for k in range(1,10)) and ds[9]+7>=97-1
primes=(2,3,5,7,11,13)
ALL=list(product(range(5),range(3),range(2),range(2),range(2),range(2)))
assert len(ALL)==240
def test(c7,bottleneck):
    c=dict(zip(primes,(1,2,8,c7,37,45)))
    @lru_cache(None)
    def dp(ex):
        if sum(v>0 for v in ex)<=1: return 0
        return min(p*dp(ex[:i]+(ex[i]-1,)+ex[i+1:])+c[p]
                   for i,p in enumerate(primes) if ex[i])
    def full(ex):
        z=[]
        for i,k in enumerate(ex):
            if not k: continue
            rest=tuple(p for j,p in enumerate(primes) for t in range(ex[j]) if i!=j)
            for perm in set(permutations(rest)):
                e=0
                for p in perm: e=e*p+c[p]
                z.append(e)
        return min(z)
    out={}
    for ex in ALL:
        n=prod(p**v for p,v in zip(primes,ex))
        if n==1:continue
        e=dp(ex)
        assert e==full(ex),(n,e,full(ex))
        out[n]=e
    bound=max(F(e,n-1) for n,e in out.items())
    assert [n for n,e in out.items() if F(e,n-1)==bound]==[bottleneck]
    assert len(out)==239
    print('c7',c7,'bottleneck',bottleneck,'n77 excess',out[77],'uniform bound',3+bound)
    return bound,out
old,_=test(20,77)
new,out=test(19,143)
assert old==F(5,19) and new==F(37,142) and out[77]==19 and out[1001]==246
assert 3*77-2+out[77]==248 and F(107,425)<new<old
print('PASS: new uniform bound 463/142; all 239 cases agree.')
