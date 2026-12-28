"""Integer comparisons for the transition windows. No floating-point maximization.
Compare every feasible slice with a second calculation using an allowance of j+1 rows.
Print exact outward intervals for the two-sided estimates near several transitions.
"""
from fractions import Fraction as Q
from math import comb, isqrt
def ceildiv(a,b):
    return (a+b-1)//b
def upper_by_rows(v,q,d):
    # With j+1 rows the capacity inequality permits a <= j p.
    f = min(v//2, v-1-d)
    return max(Q(comb(v,min(f,j*(d+q))),j+1)
               for j in range(ceildiv(f,q+d)+1))
def check_small():
    count = 0
    for v in range(2,63):
        for q in (1,2,4,9):
            for d in range(1,v):
                top = max(Q(comb(v,a),1+ceildiv(a,d+q)) for a in range(v-d))
                assert top == upper_by_rows(v,q,d)
                if d==v-1:
                    assert top==1
                count+=1
    print('slice scan agrees with row allowances',count)
def intervals(x):
    # Exact bounds in millionths
    return (x.numerator*10**6//x.denominator,ceildiv(x.numerator*10**6,x.denominator))
def windows():
    print('v q k offset-in-sqrt-v/4 lower/Bv upper/Bv in millionths, rounded out')
    for k in (1,2,3):
        for m in (36,120):
            v=m*m
            q=2
            b=comb(v,v//2)
            for t in (-3,-1,0,1,3):
                d=v//(2*k)+t*m//4
                u=upper_by_rows(v,q,d)
                # Keep an explicit admissible core; no search over lower-bound parameters
                r=v.bit_length()
                assert 0<r<=d
                amax=min(v//2,v-d-1)
                pairs=[(min(amax,j*(d+1-r)),j) for j in (k,k+1)]
                l=max(Q(comb(v,a)-comb(v-r,a),1+j) for a,j in pairs)
                assert 0<l<=u
                print(v,q,k,t,intervals(l/b)[0],intervals(u/b)[1])
def tails():
    cases=0
    for v in [17,32,97,250,601,1502]:
        for q in [1,3]:
            for d in range((v+1)//2,v-1):
                a=v-d-1
                assert 1<=a<=d
                r=d+1-a
                assert v-r==2*a
                u=upper_by_rows(v,q,d)
                assert 2*u==comb(v,a)
                assert 0<comb(v,a)-comb(2*a,a)<=2*u
                cases+=1
    print('nonzero upper-tail slices',cases)
if __name__=='__main__':
    check_small()
    windows()
    tails()

