"""Exact test of Study 00, Theorem 6. All 2^15 effective layouts.
Use integer sign strings, positive and negative ticket counts, no LP.
Runs in an extracted folder with Python 3.10 or later.
"""
from fractions import Fraction as Q
from collections import Counter
from math import lcm

if not __debug__:
    raise RuntimeError("Assertions required")

# Derive the words from parity checks and the shapes from containment.
bits=range(512)
def line(i,d):
    return sum(1<<(i+j*d) for j in range(3))
rows={line(i,1) for i in (0,3,6)}
cols={line(i,3) for i in range(3)}
code={x for x in bits if not any((x&g).bit_count()%2 for g in rows|cols)}
A=sorted(x for x in code if x.bit_count()==4)
B=sorted(x for x in code if x.bit_count()==6)
def in_mask(x,m):
    return (x&m)==x
def visible(m):
    return tuple(a for a in A if in_mask(a,m))
regions=[s for s in bits if not any(in_mask(b,s) for b in B)]
types=sorted({visible(m) for m in regions}-{()})
assert len(regions)==478 and Counter(map(len,types))=={1:9,3:6}
def union(t):
    result=0
    for x in t: result |= x
    return result
assert {union(t) for t in types if len(t)==3}=={511^g for g in rows|cols}
def monomial(x,s):
    return 1-2*((x&s).bit_count()%2)
r=[sum(monomial(x,s) for x in A) for s in bits]
v=[sum(monomial(x,s) for x in B) for s in bits]

def ticket_check(e,u,lam):
    # Twice the positive and negative parts of the perturbed signed law
    # are the two input distributions. Scale them to integer tickets.
    h=8*e/3
    d=Q(8,9)+4*e/3
    delta=[(h*r[s]+d*v[s]+2*lam*(monomial(u,s)+Q(v[s],18)))/512 for s in bits]
    unit=lcm(*(x.denominator for x in delta))
    w=[int(x*unit) for x in delta]
    assert sum(w)==0 and sum(abs(x) for x in w)==2*unit
    assert Q(sum(v[s]*w[s] for s in bits),12*unit)==d/2+lam/18
    assert all((1 if w[s]>0 else -1 if w[s]<0 else 0)*8==3*v[s]-1-r[s] for s in bits)
    ok=0
    for i,t in enumerate(types):
        if not lam or u not in t or (e and len(t)==1):
            ok |= 1<<i
    # Use actual marginal histograms for every allowed region. This
    # includes all copies of the same type with extra observed sites.
    for m in regions:
        sums={}
        for s,n in enumerate(w):
            b=s&m
            sums[b]=sums.get(b,0)+n
        tv=Q(sum(map(abs,sums.values())),2*unit)
        t=visible(m)
        assert (tv<=2*e)==(not t or bool(ok & (1<<types.index(t))))
    return ok

def layout_stats(e):
    base=ticket_check(e,A[0],Q(0))
    assert base==32767
    lam=min(2*e/3,(1-3*e)/2) if e else Q(1,2)
    certs=[ticket_check(e,x,lam) for x in A]
    good=Counter()
    for layout in range(1<<len(types)):
        selected=[t for i,t in enumerate(types) if (1<<i)&layout]
        # Lower obstruction is detected independently by membership
        # in the masks of admissible perturbation certificates.
        improvement=any((layout&~c)==0 for c in certs)
        got={union(t) for t in selected if len(t)==3}
        parallel=any(all((511^g) in got for g in group) for group in [rows,cols])
        covered=all(any(x in t for t in selected) for x in A)
        sufficient=parallel if e else covered
        assert improvement!=sufficient
        if sufficient: good[len(selected)]+=1
    assert min(good)==3 and good[3]==2
    print("PASS eps",e,"all 32768 layouts,",sum(good.values()),"optimal, two optimal triples, strict penalty at least",lam/18,"otherwise")
    return good
exact=layout_stats(Q(0))
noisy=layout_stats(Q(1,6))
assert sum(noisy.values())==15*512 and sum(exact.values())>sum(noisy.values())
print("PASS integer tickets on all 478 regions per witness. Other tolerances follow from the written inequalities.")

