"""Separate, standard-library exact audit of selected product influence claims.
No imports from the supplied NIGHTFALL checkers. Finite tests are not proofs.
Run: python3 NIGHTFALL_product_independent_audit.py
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import hashlib,json,sys

atoms=tuple(product(range(3),repeat=2))
comparisons=[tuple(int(x[i]!=y[i]) for i in range(2)) for x in atoms for y in atoms]

def sqrtrational(x):
    if x<0:raise ValueError(x)
    p,q=isqrt(x.numerator),isqrt(x.denominator)
    if p*p!=x.numerator or q*q!=x.denominator:
        raise ValueError('fixture not exact square')
    return Q(p,q)

def one_law(marg):
    return [marg[0][x[0]]*marg[1][x[1]] for x in atoms]

def calc(values,marg):
    mu=one_law(marg)
    mean=sum(w*v for w,v in zip(mu,values))
    V=sum(w*(v-mean)**2 for w,v in zip(mu,values))
    rows=[]
    for k,x in enumerate(atoms):
        # Independent exact primal-dual derivation for two coordinates:
        # min(a+b) subject to a>=A, b>=B, a+b>=C.
        A=B=C=Q(0)
        for j,y in enumerate(atoms):
            dist=abs(values[k]-values[j]); mask=(x[0]!=y[0],x[1]!=y[1])
            if mask==(1,0):A=max(A,dist)
            elif mask==(0,1):B=max(B,dist)
            elif mask==(1,1):C=max(C,dist)
        rows.append((A+max(Q(0),C-A-B),B))
    K=max(map(sum,rows))
    L=[];I=[]; boundaries=[]
    for i in range(2):
        directed=absolute=square=Q(0)
        for k,x in enumerate(atoms):
            for s,ps in enumerate(marg[i]):
                y=list(x);y[i]=s; j=atoms.index(tuple(y)); delta=values[k]-values[j]
                mass=mu[k]*ps
                directed+=mass*max(Q(0),delta)
                absolute+=mass*abs(delta)
                square+=mass*delta*delta
        L.append(2*absolute); I.append(square/2); boundaries.append(directed)
        assert directed==L[-1]/4
    M=max(L); C=Q(3,2)*K*K*M
    return mu,rows,K,L,I,V,C,boundaries

def check_boolean_two_draw():
    marg=[(Q(1,3),Q(1,3),Q(1,3)),(Q(1,13),Q(4,13),Q(8,13))],[(Q(1,2),Q(1,3),Q(1,6)),(Q(1,8),Q(3,8),Q(1,2))]
    count=0; tight=0; positive=0
    for law in marg:
        for mask in range(1,511):
            f=[Q((mask>>i)&1) for i in range(9)]
            mu,rows,K,L,I,V,C,b=calc(f,law)
            for w in ((Q(1),Q(1)),(Q(1),Q(7,3))):
                lhs=Q(0)
                for a,x in enumerate(atoms):
                    if f[a]!=1:continue
                    for d,y in enumerate(atoms):
                        if f[d]!=0:continue
                        den=sum(w[i]*rows[a][i]*rows[d][i] for i in range(2) if x[i]!=y[i])
                        assert den>0, ('zero certificate overlap',mask,x,y)
                        lhs+=mu[a]*mu[d]/den; positive+=1
                rhs=sum(bi/wi for bi,wi in zip(b,w))
                assert lhs<=rhs,('two draw',mask,law,w,lhs,rhs)
                tight+=lhs==rhs;count+=1
    return {'comparisons':count,'equality_cases':tight,'positive_crossing_pairs_checked':positive}

def check_mixed_medians():
    laws=[[(Q(1,3),)*3,(Q(1,3),)*3],
          [(Q(1,5),Q(1,5),Q(3,5)),(Q(2,9),Q(4,9),Q(1,3))],
          [(Q(1,97),Q(2,97),Q(94,97)),(Q(1,3),)*3]]
    # all 3^9 ternary-valued functions on 3x3 for each law, exact integers/rationals
    total=0; mixed=0; best_num=Q(0); best_ratio=Q(0); best_mask=0
    for law in laws:
        for bits in product((-1,0,1),repeat=9):
            f=tuple(map(Q,bits))
            mu,rows,K,L,I,V,C,b=calc(f,law)
            if not V:continue
            # Choose one exact median, preserving ties and atom mass.
            cumul=Q(0); m=None
            for val in sorted(set(f)):
                cumul+=sum(mu[i] for i in range(9) if f[i]==val)
                if cumul>=Q(1,2):m=val;break
            eu=sum(mu[i]*max(Q(0),f[i]-m) for i in range(9))
            ez=sum(mu[i]*max(Q(0),m-f[i]) for i in range(9))
            # for f in {-1,0,1}, positive quantities are integer 0,1,2.
            alpha=sum(mu[i]*max(Q(0),f[i]-m)**Q(3,2) for i in range(9)) if False else None
            # evaluate half-integral moments through exact symmetric roots of 1 and 2
            if any(abs(f[i]-m)==2 for i in range(9)):
                # Mixed side is empty when median is endpoint -1 or 1 on this grid.
                assert not (any(v>m for v in f) and any(v<m for v in f))
                alpha=beta=Q(0)
            else:
                alpha=sum(mu[i] for i in range(9) if f[i]>m)
                beta=sum(mu[i] for i in range(9) if f[i]<m)
            assert 8*alpha*beta<=C,('cross-median',bits,law)
            # H^2=512/125; square to retain exact rational arithmetic.
            assert 512*V**3<=4500*K**4*max(L)**2,('median',bits,law)
            assert max(I)**2*125**3*sum(L)**2*K**4>=512*15*V**5,('certificate',bits,law)
            count_ratio=(8*alpha*beta/C) if C else 0
            if count_ratio>best_ratio:best_ratio,best_mask=count_ratio,bits
            total+=1
            mixed+=alpha>0 and beta>0
    return {'functions_nonconstant_checked':total,'both_sides_of_median':mixed,
            'largest_cross_ratio':str(best_ratio),'maximizer':best_mask}

if __name__=='__main__':
    out={'independent_boolean_two_draw':check_boolean_two_draw(),
         'independent_mixed_median':check_mixed_medians(),
         'python':sys.version.split()[0]}
    payload=json.dumps(out,sort_keys=True,indent=2)+'\n'
    print(payload)
    with open('independent_audit_results.json','w') as fp:fp.write(payload)
