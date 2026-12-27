#!/usr/bin/env python3
"""Independent exact checks of a product-space Boolean corollary on address functions.
These are examples, not a verification of the arbitrary-space theorem.
Uses fractions.Fraction and the exact rational comparison pi>3.
"""
from fractions import Fraction as Q
from itertools import product
import hashlib, json

# Address function g(j,x_1,...,x_n) = x_j, with independent selector J,
# and fair independent binary data bits x_i.
def exact_bruteforce_address(prob):
    n=len(prob)
    states=[(j, bits) for j in range(n) for bits in product((0,1),repeat=n)]
    mu={(j,bits):prob[j]/2**n for j,bits in states}
    def f(state):
        j,bits=state
        return bits[j]
    expected=sum(mu[s]*f(s) for s in states)
    var=sum(mu[s]*(f(s)-expected)**2 for s in states)
    # I_i = E Var(f | X_{-i}) by explicit conditional resampling.
    infl=[]
    for i in range(n+1):
        e=Q(0)
        for s in states:
            j,bits=s
            if i==0:
                for jj in range(n):
                    t=(jj,bits)
                    e+=mu[s]*prob[jj]*Q((f(s)-f(t))**2,2)
            else:
                idx=i-1
                for alt in (0,1):
                    bb=list(bits)
                    bb[idx]=alt
                    t=(j,tuple(bb))
                    e+=mu[s]*Q(1,2)*Q((f(s)-f(t))**2,2)
        infl.append(e)
    theory=[(Q(1)-sum((q*q for q in prob),Q(0)))/4]+[q/4 for q in prob]
    assert var==Q(1,4)
    assert infl==theory,(infl,theory)
    # degree 2 and pi>3 imply predicted coefficient 16/pi^4 < 16/81.
    assert max(infl) > Q(16,81)*var/(2**4)
    return {'n':n,'weights':[str(x) for x in prob], 'variance':str(var),
            'influences':[str(x) for x in infl], 'max_influence':str(max(infl))}

def main():
    cases=[]
    for n in (2,3,4,5,7):
        cases.append(exact_bruteforce_address([Q(1,n)]*n))
        cases.append(exact_bruteforce_address([Q(2**j,2**n-1) for j in range(n)]))
    result={'corollary':'max_i I_i(g) >= 16 Var(g)/(pi^4 d^4) for Boolean g on finite independent product alphabets',
            'status':'analytically derived conditional on Lemmas A, B and the imported inequalities; examples checked exactly; not a globally original priority finding',
            'family':'address function: selector n-way symbol and n independent fair bits, degree at most 2',
            'cases':cases}
    path='boolean_corollary_cases.json'
    with open(path,'w') as f:json.dump(result,f,indent=2)
    print('PASS:',len(cases),'complete rational enumeration cases')
    print('n=7 nonuniform:',cases[-1]['max_influence'])
    print('wrote',path)

if __name__=='__main__': main()
