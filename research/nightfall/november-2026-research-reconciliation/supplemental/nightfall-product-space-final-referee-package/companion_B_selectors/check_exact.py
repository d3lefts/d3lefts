#!/usr/bin/env python3
"""Independent exact multialphabet Chebyshev-selector checker.

Works with N=3 (m=3, c=1/2): all numbers rational. Tests every vertex of
an auxiliary 5-selector cube, with conflicting proposed symbols, checks
probability simplex, endpoints, full expectation identity and Boolean
Möbius degree. This checks an exact nontrivial instance, not the limiting
proof of the universal certificate cost.
"""
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

# Three physical coordinates. Competing symbols 1 and 2 both proposed at 0.
base = (0,0,0)
proposals = [(1,0,0),(2,0,0),(1,1,0),(0,1,0),(0,0,2)]
N=3
m=3

def H(t):
    # (1 - T_3(1 - t/2))/2, T_3(z)=4z^3-3z.
    z=F(1)-F(t,2)
    return (F(1)-(4*z*z*z-3*z))/2

def selector_law(vertex, i):
    proposal_counts={s:0 for s in range(3)}
    for on,word in zip(vertex,proposals):
        if on and word[i]!=base[i]: proposal_counts[word[i]] += 1
    t=sum(proposal_counts.values())
    assert t<=N
    ps={0:F(1)-H(t)}
    for s in (1,2): ps[s]=F(proposal_counts[s],t)*H(t) if t else F(0)
    assert sum(ps.values())==1 and all(F(0)<=p<=F(1) for p in ps.values())
    return ps

# Original degree-1 bounded function on 3-symbol coordinates.
components=[(F(0), F(1,5), F(-1,7)),(F(0),F(1,8),F(1,12)),(F(0),F(-1,6),F(1,10))]
def f(point): return sum((components[i][point[i]] for i in range(3)), F(0))
assert max(abs(f(x)) for x in itertools.product(range(3), repeat=3))<=1

cube=list(itertools.product((0,1), repeat=len(proposals)))
values={}
conflicting_cases=0
for vertex in cube:
    distributions=[selector_law(vertex,i) for i in range(3)]
    if vertex[0] and vertex[1]: conflicting_cases+=1
    # Independence under P_i: exact evaluation as a 3^3 rational sum.
    val=sum((distributions[0][a]*distributions[1][b]*distributions[2][c]*f((a,b,c))
             for a,b,c in itertools.product(range(3),repeat=3)), F(0))
    values[vertex]=val
    if sum(vertex)==0: assert val==f(base)
    if sum(vertex)==1:
        index=vertex.index(1)
        assert val==f(proposals[index]),(index,val,f(proposals[index]))

# Möbius inversion recovers unique multilinear polynomial on selector cube.
coeff={}
for mask in cube:
    support=[i for i,v in enumerate(mask) if v]
    coeff[mask]=sum(((-1)**(len(support)-len(subset)) * values[tuple(int(i in subset) for i in range(len(proposals)))]
                    for k in range(len(support)+1) for subset in itertools.combinations(support,k)), F(0))
assert all(c==0 for mask,c in coeff.items() if sum(mask)>m), \
    [(mask,str(c)) for mask,c in coeff.items() if sum(mask)>m]

# Exact univariate Chebyshev properties for integer counts t in 0..3.
assert H(0)==0 and H(1)==1
assert all(0<=H(t)<=1 for t in range(4))
assert H(2)==F(1,2) and H(3)==0

# Basepoint sensitivity instance of the imported FHKL theorem.
change_sum=sum(abs(values[tuple(int(i==j) for i in range(len(proposals)))]-values[(0,)*len(proposals)]) for j in range(len(proposals)))
assert change_sum<=2*(m**2)
REPORT={"engine":"fractions.Fraction", "N":N,"m":m,"auxiliary_selectors":len(proposals),
        "simplex_vertices_checked":len(cube), "conflicting_selector_vertices":conflicting_cases,
        "high_degree_coefficients_zero":sum(sum(mask)>m for mask in coeff),
        "max_nonzero_degree":max([sum(mask) for mask,c in coeff.items() if c != 0] or [0]),
        "basepoint_absolute_increment":str(change_sum), "passed":True,
        "scope":"One exact finite instance; does not establish universal cost or limit"}
Path(__file__).with_name('result.json').write_text(json.dumps(REPORT,indent=2,sort_keys=True)+'\n')
print(json.dumps(REPORT,indent=2,sort_keys=True))
