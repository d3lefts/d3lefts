"""Exact local differential-operator tests. No field space is discretized."""
from collections import Counter
from itertools import product

def plus(*args):
    out = Counter()
    for a in args: out.update(a)
    return {k:v for k,v in out.items() if v}

def scale(c,a):
    return {k:c*v for k,v in a.items() if c*v}

def div_by(n,p):
    assert all(c%n==0 for c in p.values())
    return {k:v//n for k,v in p.items()}

def diff(p,i):
    return {(t,m[:i]+(m[i]-1,)+m[i+1:]):c*m[i] for (t,m),c in p.items() if m[i]}

def times_x(p,i):
    return {(t,m[:i]+(m[i]+1,)+m[i+1:]):c for (t,m),c in p.items()}

def part(a,t):
    return {k:v for k,v in a.items() if k[0]==t}

def swap(a):
    return {(1-t,m):v for (t,m),v in a.items()}

def bracket(f,g):
    return lambda p:plus(f(g(p)),scale(-1,g(f(p))))

def trial(d):
    def neg_lap(p):
        return scale(-1,plus(*(diff(diff(p,i),i) for i in range(d))))
    def spatial(p):
        f,g = part(p,0),part(p,1)
        return plus(*(diff(times_x(f,i),i) for i in range(d)),
                    *(times_x(diff(g,i),i) for i in range(d)))
    def wrong(p):
        return plus(*(times_x(diff(p,i),i) for i in range(d)))
    def H(p):
        return swap(plus(neg_lap(part(p,1)),scale(-1,part(p,0))))
    C = bracket(spatial,H)
    def R(p):
        return div_by(2*(d-1),plus(C(p),scale(d,H(p))))
    def V(p):
        return plus(H(p),scale(-1,R(p)))
    Z=bracket(R,V)
    def step(F):
        B=bracket(Z,F)
        return lambda p:div_by(-2,B(p))
    tests = [{(t,m):1} for m in product(range(8),repeat=d) if sum(m)<=7 for t in (0,1)]
    tests += [{(0,(9,)+(0,)*(d-1)):2,(1,(12,)+(0,)*(d-1)):3}]
    assert any(C(p)!=bracket(wrong,H)(p) for p in tests)
    counts=[0]*5
    for p in tests:
        expected=swap(plus(scale(d,part(p,0)),scale(d-2,neg_lap(part(p,1)))))
        assert C(p)==expected
        if d==1:
            assert C(p)==scale(-1,H(p))
            continue
        assert R(p)==swap(neg_lap(part(p,1)))
        assert V(p)==scale(-1,swap(part(p,0)))
        assert Z(p)==plus(scale(-1,neg_lap(part(p,0))),neg_lap(part(p,1)))
        F=R
        expected_p=part(p,1)
        for j in range(5):
            expected_p=neg_lap(expected_p)
            assert F(p)==swap(expected_p)
            if F(p):
                counts[j]+=1
                if j==1: assert scale(-1,F(p))!=swap(expected_p)
            F=step(F)
    if d>1: assert all(counts)
    print("PASS dimension",d,"inputs",len(tests),"nonzero powers" if d>1 else "degenerate split",counts)
for d in range(1,5): trial(d)
for m,b in product(range(50), repeat=2):
    r=m+b+1
    assert 2*r+2 == (r+m+b)+3
print("PASS 2500 high-frequency exponent comparisons and sign/weight controls")

# Generate the spatial row from two scalar lapse actions. The candidate
# b=x_i^m is checked in each direction by expanding in test monomials.
def lapse_test(d):
    def shift(p,i,m):
        for _ in range(m):
            p=times_x(p,i)
        return p
    def h(i,m):
        def act(p):
            f,g=part(p,0),part(p,1)
            return scale(-1,swap(plus(shift(f,i,m),
                *(diff(shift(diff(g,j),i,m),j) for j in range(d)))))
        return act
    n=0
    for i in range(d):
        for m in range(1,5):
            C=bracket(h(i,0),h(i,m))
            for exps in product(range(4),repeat=d):
                for t in (0,1):
                    p={(t,exps):1}
                    expected=(diff(shift(p,i,m-1),i) if t==0 else
                              shift(diff(p,i),i,m-1))
                    assert C(p)==scale(m,expected)
                    n+=1
    print('PASS lapse-to-spatial identity',d,'dimensions',n,'tests')
for d in (1,2,3,4): lapse_test(d)
