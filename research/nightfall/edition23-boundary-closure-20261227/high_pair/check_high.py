"""Exact elementary high-boundary checker, standard library only.
All search space is F_3^5. No approximate solver is needed for replay.
"""
from itertools import product,combinations,permutations
from fractions import Fraction as F
from pathlib import Path
import json
W=list(product(range(3),repeat=5)); idx={w:i for i,w in enumerate(W)}
B=[(i,j,a,b) for i,j in combinations(range(5),2) for a,b in product(range(3),repeat=2)]
bits=[sum(1<<k for k,w in enumerate(W) if w[i]==a and w[j]==b) for i,j,a,b in B]
full=(1<<243)-1
data=json.loads(Path(__file__).with_name('dual_certificates.json').read_text())
static={
 ('00000','01111','10122'):[20,30,31,33,34,83,86],
 ('00000','01111','10222'):[11,21,22,24,25,65,68],
 ('00000','01111','12222'):[2,12,13,15,16,38,41],
 ('00000','01111','10122','12201'):[2,6,8,22,48,50],
 ('00000','01111','10122','22201'):[2,4,5,15,16,38],
 ('00000','01111','10122','12201','21220'):[2,4,15,16,38],
 ('00000','01111','10122','12201','21220','22012'):[2,4,16,38],
}
# Enumerate every d>=4 code containing zero by ordered clique expansion.
nbr=[{j for j,v in enumerate(W) if sum(a!=b for a,b in zip(w,v))>=4} for w in W]
allcodes={s:set() for s in range(1,7)}
def enumerate_codes(code,avail):
 n=len(code);assert n<=6
 allcodes[n].add(code)
 for j in sorted(avail):
  enumerate_codes(code+(j,),{k for k in avail&nbr[j] if k>j})
enumerate_codes((0,),nbr[0])
assert [len(allcodes[s]) for s in range(1,7)]==[1,112,2216,5760,960,192]
# Show the 12 proposed normal forms exhaust all zero-containing codes by
# explicit orbit generation, independent of the original canonical search.
covered={s:set() for s in range(1,7)}
np_types=[0]*6
strict=0;pack=0
for record in data:
 words=record['S'];S=[tuple(map(int,w)) for w in words];s=len(S);np_types[s-1]+=1
 assert len(set(S))==s and all(sum(a!=b for a,b in zip(u,v))>=4 for u,v in combinations(S,2))
 sm=sum(1<<idx[w] for w in S)
 orbit=set()
 for origin in S:
  T=[tuple((a-b)%3 for a,b in zip(w,origin)) for w in S]
  for p in permutations(range(5)):
   for sign in product((1,2),repeat=5):
    orbit.add(tuple(sorted(idx[tuple(sign[k]*w[p[k]]%3 for k in range(5))] for w in T)))
 assert orbit<=allcodes[s]
 assert not covered[s]&orbit
 covered[s]|=orbit
 # A disjoint geometric packing of 10-s cells avoiding S is enough,
 # as each such cell meets A by strength 2 and singleton cells give s extras.
 if tuple(words) in static:
  chosen=static[tuple(words)]
  assert len(chosen)==10-s and len(set(chosen))==len(chosen)
  mask=0
  for j in chosen:
   assert 0<=j<90 and not bits[j]&sm and not bits[j]&mask
   mask|=bits[j]
  pack+=1
  print('PACK',s,' '.join(words),'cells',chosen,'orbit',len(orbit))
 else:
  # Every pair cell avoiding S contains at least two rows of R=A\S.
  weights={j:F(w) for j,w in record['weights']}
  assert len(weights)==len(record['weights'])
  assert all(0<=j<90 and w>=0 and not bits[j]&sm for j,w in weights.items())
  for k in range(243):
   if not sm>>k&1:assert sum(w for j,w in weights.items() if bits[j]>>k&1)<=1
  lb=s+2*sum(weights.values())
  assert lb==F(record['lower_bound']) and lb>17
  strict+=1
  print('BOUND',s,' '.join(words),'rows >=',lb,'orbit',len(orbit))
assert np_types==[1,2,5,2,1,1]
assert covered==allcodes and strict==5 and pack==7
print('PASS exhaustive singleton-code orbits:',sum(map(len,allcodes.values())), 'codes,',sum(np_types),'types; all CA<=17 admit packing10.')
