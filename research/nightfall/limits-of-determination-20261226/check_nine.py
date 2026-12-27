from fractions import Fraction as F
from collections import Counter
from itertools import combinations
import json
N=9; allsets=range(1<<N)
C=[x for x in allsets if all((x & sum(1<<(3*i+j) for j in range(3))).bit_count()%2==0 for i in range(3)) and all((x & sum(1<<(3*i+j) for i in range(3))).bit_count()%2==0 for j in range(3))]
A=[x for x in C if x.bit_count()==4]; B=[x for x in C if x.bit_count()==6]
assert (len(C),len(A),len(B))==(16,9,6)
def chi(s,b):return (-1)**((s&b).bit_count()%2)
r=[sum(chi(s,b) for b in A) for s in allsets]; v=[sum(chi(s,b) for b in B) for s in allsets]
assert Counter(zip(r,v))=={(9,6):32,(1,-2):288,(-3,2):192}
assert all((F(w,6)-F(1+z,18))**2==F(16,81) for z,w in zip(r,v))
def law(a,t): return [(1+a*z+t*w)/512 for z,w in zip(r,v)]
def valid(p):return sum(p)==1 and min(p)>=0
lo=law(F(1,9),F(-1,3));hi=law(F(1,9),F(5,9));assert valid(lo) and valid(hi)
assert sum(x>0 for x in lo)==288 and sum(x>0 for x in hi)==224 and all(not(x and y) for x,y in zip(lo,hi))
# Compute every regional marginal by summing over each hidden sign; integer scaling with rational entries.
def marginal(p,S):
 q={}
 for s,x in enumerate(p):q[s&S]=q.get(s&S,0)+x
 return q
same=[S for S in allsets if marginal(lo,S)==marginal(hi,S)]
assert same==[S for S in allsets if not any(b&S==b for b in B)]
assert Counter(S.bit_count() for S in same)=={0:1,1:9,2:36,3:84,4:126,5:126,6:78,7:18}
# Every regional law has Fourier terms precisely indexed by contained codewords.
# Group identical contained codewords and use full sign extensions of their characters.
region={S:tuple(b for b in C if b&S==b) for S in allsets}
groups=set(region.values())
uv={G:Counter(zip([sum(chi(s,b) for b in G if b in A) for s in allsets],[sum(chi(s,b) for b in G if b in B) for s in allsets])) for G in groups}
Gk={k:set(region[S] for S in allsets if S.bit_count()<=k) for k in range(10)}
def dist(G,h,d):return sum(n*abs(h*u+d*w) for (u,w),n in uv[G].items())/1024
# Verify piecewise expressions at every possible change of slope; distance convex piecewise linear.
checks=0
for k in range(10):
 for d in sorted({F(i,54) for i in range(73)}|{F(8,9),F(32,27),F(16,15)}):
  h=F(2,3)*d if k==9 else max(F(0),2*d-F(16,9))
  assert valid(law(F(1,9)+h,F(-1,3)+d))
  measured=max(dist(G,h,d) for G in Gk[k]); expected=0 if k<=3 else h/2 if k<=5 else d/2 if k==6 else max(d/2,5*d/4-F(8,9)) if k==7 else max(d/2,d-F(4,9)) if k==8 else 3*d/4
  assert measured==expected,(k,d,measured,expected); checks+=1
# All effective layouts: available rectangles and available strips. Enumerate every subset of 15 distinct nonempty accessible groups.
allowed=set(region[S] for S in same); options=[G for G in allowed if len(G)>1]; assert len(options)==15
amask={G:sum(1<<i for i,a in enumerate(A) if a in G) for G in options}
rowstrips=[sum(1<<(3*i+j) for i in pair for j in range(3)) for pair in combinations(range(3),2)]
colstrips=[sum(1<<(3*i+j) for j in pair for i in range(3)) for pair in combinations(range(3),2)]
rowset=set(region[S] for S in rowstrips); colset=set(region[S] for S in colstrips); assert len(rowset)==len(colset)==3
# For each omitted rectangle, independently check the strict-loss witness on every group eligible under a failing layout.
witnesses=0
for eps in [F(0),F(1,12),F(1,6),F(1,4),F(5,16)]:
 h=8*eps/3; d=F(8,9)+4*eps/3; lam=F(1,2) if eps==0 else min(2*eps/3,(1-3*eps)/2)
 for a in A:
  m=[(h*z+d*w)/2+lam*(chi(s,a)+F(w,18)) for s,(z,w) in enumerate(zip(r,v))]
  assert sum(m)==0 and sum(map(abs,m))==512
  p=[max(x,F(0))*2/512 for x in m];q=[max(-x,F(0))*2/512 for x in m];assert valid(p) and valid(q)
  assert sum(x*F(w,6) for x,w in zip(m,v))/512==d/2+lam/18
  for G in allowed:
   if (a not in G) or (eps>0 and len(G)==2):
    # difference of classical sign marginals on one representative S for the group
    S=next(S for S in same if region[S]==G); pS=marginal(p,S); qS=marginal(q,S)
    assert sum(abs(pS[s]-qS[s]) for s in pS)/2<=2*eps
    witnesses+=1
layout_count=0
for mask in range(1<<15):
 gs={G for i,G in enumerate(options) if mask>>i&1}; covered=0; stripcover=0
 for G in gs:
  covered|=amask[G]
  if len(G)==4:stripcover|=amask[G]
 assert (stripcover==511)==(rowset<=gs or colset<=gs)
 if covered==511: assert len(gs)>=3
 layout_count+=1
print(json.dumps({'codewords':len(C),'rectangles':len(A),'six_sets':len(B),'sign_spectrum':{str(k):n for k,n in Counter(zip(r,v)).items()},'endpoint_supports':[288,224],'regional_marginals_checked':512,'identical_regions':len(same),'distance_formula_exact_checks':checks,'strict_witness_regional_checks':witnesses,'effective_layouts_checked':layout_count,'result':'PASS'},indent=2))
