from flint import acb, arb, ctx, __version__, __FLINT_VERSION__
from fractions import Fraction as Q
import json,math,time,sys
ctx.prec=128
N=int(sys.argv[1]) if len(sys.argv)>1 else 1000
delta=Q(1,10000)
start=time.monotonic()
z=acb.zeta_zeros(1,N)
g=[x.imag for x in z]
assert len(g)==N and all(x.real==arb(1)/2 for x in z)
assert all(g[i]<g[i+1] for i in range(N-1))
# FLINT zeta_zeros is an isolation/counting routine for consecutive zeros.
# Independently check the count at a boundary between g[N-1] and g[N].
next_g=acb.zeta_zero(N+1).imag
assert g[-1]<next_g
upper=math.ceil(float(g[-1].upper()))
if not arb(upper)<next_g: upper=(g[-1]+next_g)/2
assert g[-1]<arb(upper)<next_g and arb(upper).zeta_nzeros()==N
min_gap=None;count=0
for i in range(N):
    for j in range(i):
        d=g[i]-g[j]
        lo,hi=0,N
        while lo<hi:
            mid=(lo+hi)//2
            if g[mid]<d: lo=mid+1
            elif d<g[mid]: hi=mid
            else: raise AssertionError((i,j,mid,d,g[mid]))
        gaps=[]
        if lo: gaps.append(d-g[lo-1])
        if lo<N: gaps.append(g[lo]-d)
        assert all(x>0 for x in gaps)
        for v in gaps:
            v=v.lower()
            if min_gap is None or v<min_gap: min_gap=v
        count+=1
# Use integer upper bounds and exact cos(x) >= 1 - x²/2.
ceilings=[]
for v in g:
    n=math.ceil(float(v.upper()))
    assert v<arb(n) and n*delta<1
    ceilings.append(n)
S=sum((1-(n*delta)**2/2)**2 for n in ceilings)
# greatest 1/1000 decimal strictly below sqrt(S)-1/2, exact rational.
q=math.floor(1000*(math.sqrt(float(S))-.5))
while (Q(q,1000)+Q(1,2))**2>=S: q-=1
while (Q(q+1,1000)+Q(1,2))**2<S: q+=1
assert (Q(q,1000)+Q(1,2))**2<S
print('python-flint',__version__,'FLINT',__FLINT_VERSION__,'precision',ctx.prec)
print('zeros',N,'count boundary',upper,'pairs',count,'minimum rigorous gap lower',min_gap)
print('last zero',g[-1],'delta',delta,'sum-square exact',S,'strict normalized C lower',Q(q,1000))
print('elapsed',round(time.monotonic()-start,3),'s')
with open(f'/tmp/dxrg-intake/zeros-{N}.json','w') as f:
    json.dump({'N':N,'delta':str(delta),'zeros':[str(v) for v in g],'ceilings':ceilings,'first_missing':str(next_g),'count_boundary':str(upper),'pairs':count,'minimum_gap_lower':str(min_gap),'square_sum':str(S),'strict_C_over_F_lower':str(Q(q,1000))},f,indent=2)
