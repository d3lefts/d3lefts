"""Independent Burnside count and generator BFS for normalized 5x7 signs.
Does not use prefix-orbit construction except for final set comparison.
"""
from itertools import combinations_with_replacement, permutations
from collections import Counter, deque
from math import comb
from replay_cube import classify
M=5; N=7
V=tuple(range(1<<(M-1))); full=(1<<M)-1
# Model an orientation column as unordered pair of complementary 5-bit signs.
def normalize(x):return min(x,full^x)
def permute(x,p):return normalize(sum(((x>>p[i])&1)<<i for i in range(M)))
all_perms=[]
for p in permutations(range(M)):
 for o in V:all_perms.append(tuple(permute(x,p)^o for x in V))
assert len(set(all_perms))==16*120
# Burnside: each permutation fixes precisely multisets with constant
# multiplicity on each cycle. Count fixed total multiplicity N using DP.
def cycles(q):
 seen=set();lengths=[]
 for x in V:
  if x in seen:continue
  y=x;l=0
  while y not in seen:seen.add(y);y=q[y];l+=1
  lengths.append(l)
 return tuple(sorted(lengths))
def fixed(c):
 dp=[1]+[0]*N
 for l in c:
  for k in range(l,N+1):dp[k]+=dp[k-l]
 return dp[N]
ct=Counter(cycles(q) for q in all_perms)
a=sum(count*fixed(c) for c,count in ct.items());assert a%len(all_perms)==0
print('Burnside:',a,'/',len(all_perms),'=',a//len(all_perms),'cycle types',len(ct))
# Orbit enumeration by BFS over generator edges on the full multiset universe.
# The 4 XOR basis translations and 4 adjacent row swaps generate the action.
gens=[tuple(x^(1<<i) for x in V) for i in range(4)]
for i in range(4):
 p=list(range(M));p[i],p[i+1]=p[i+1],p[i];gens.append(tuple(permute(x,p) for x in V))
seen=set();reps=[];sizes=[]
for c in combinations_with_replacement(V,N):
 if c in seen:continue
 q=deque([c]);seen.add(c);orbits=[c]
 while q:
  z=q.popleft()
  for g in gens:
   w=tuple(sorted(g[x] for x in z))
   if w not in seen:seen.add(w);orbits.append(w);q.append(w)
 reps.append(min(orbits));sizes.append(len(orbits))
assert len(seen)==comb(16+7-1,7)==170544
assert len(reps)==a//len(all_perms)==228
r,_,_=classify(M,N)
assert set(reps)==set(map(tuple,r))
print('BFS: all',len(seen),'multisets,',len(reps),'canonical representatives; exact agreement')
print('orbit size histogram',sorted(Counter(sizes).items()))
