"""Compare the square-root law with explicit finite bounds by successive ratios.
The integer intervals are outward. Decimal predictions are diagnostics only.
"""
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from math import prod

getcontext().prec = 48
scale = 10**23

def bounds(v, steps, needed):
    # m is the index of the middle layer. Each entry encloses C(v,a)/C(v,m).
    m = v//2
    x = y = scale
    table = {m:(x,y)}
    for i in range(steps):
        p, q = m-i, v-m+i+1
        x, y = x*p//q, (y*p+q-1)//q
        if x == 0:
            break
        if m-i-1 in needed:
            table[m-i-1] = (x,y)
    if x == 0:
        steps = i+1
    assert y*10**12 < scale
    def enclosure(a):
        assert 0 <= a <= m
        if a <= m-steps:
            return 0,y
        return table[a]
    return enclosure

def trials(v):
    for k in (1,2,3,4):
        tie = -((D(k+2)/D(k+1)).ln()/2).sqrt()/k
        for z in (tie-D('0.04')/k,tie,tie+D('0.04')/k,D(0),D('0.5')):
            pos = D(v)/(2*k) + z*D(v).sqrt()
            for mode in (ROUND_CEILING, ROUND_FLOOR):
                d = int(pos.to_integral_value(rounding=mode))
                for q in (1,7):
                    yield k,z,tie,d,q

def layers(v,d,q):
    m = min(v//2,v-d-1)
    r = (v-1).bit_length()
    assert 1 <= r <= d
    for j in range(1,(m+q+d-1)//(q+d)+1):
        a = min(m,j*(q+d))
        t = min(m,j*(d+1-r))
        yield j, a, t, r

n = ties = 0
for h in (1200,120000):
    largest = D(0)
    cases = 0
    for v in (h*h,h*h+1):
        needed = {s for _,_,_,d,q in trials(v) for j,a,t,r in layers(v,d,q) for s in (a,t)}
        interval = bounds(v, 4*h, needed)
        for k,z,tie,d,q in trials(v):
            upper = {0:F(interval(0)[1],scale)}
            lower = {}
            for j,a,t,r in layers(v,d,q):
                upper[j] = F(interval(a)[1],scale*(j+1))
                miss = F(prod(range(v-t-r+1,v-t+1)),prod(range(v-r+1,v+1)))
                lower[j] = F(interval(t)[0],scale*(j+1))*(1-miss)
            lo,hi = max(lower.values()), max(upper.values())
            assert 0 < lo <= hi
            # The strictly separated branches are already forced for this finite v.
            if h == 120000 and z != tie:
                chosen = k + (z < tie)
                assert all(x < lo for j,x in upper.items() if j != chosen)
            if z == tie:
                ties += 1
                lo = min(lower[k],lower[k+1])
            expected = max((-2*k*k*min(z,D(0))**2).exp()/(k+1),D(1)/(k+2))
            if k == 1:
                expected *= (-2*max(z,D(0))**2).exp()
            deviation = max(abs(D(x.numerator)/D(x.denominator)-expected) for x in (lo,hi))
            largest = max(largest, deviation)
            cases += 1
            n += 1
    print('m',h,'v=m^2 or m^2+1, trials',cases,'largest absolute deviation',format(largest,'.8f'))
print('total trials',n,'with two branches at the predicted switch',ties)

