from itertools import combinations,product
from functools import lru_cache
A=[tuple((int(x)+c)%3 for x in w) for w in ['00000','00112','01022','01201','02210','02121'] for c in range(3)]
n=len(A)
adj=[sum(1<<j for j,b in enumerate(A) if j!=i and sum(x==y for x,y in zip(a,b))>=2) for i,a in enumerate(A)]
assert all(a.bit_count()==10 for a in adj)
@lru_cache(None)
def matching(mask):
 if not mask:return True
 k=(mask&-mask).bit_length()-1;remaining=mask^(1<<k)
 return any(matching(remaining^(1<<j)) for j in range(n) if (remaining&adj[k])>>j&1)
@lru_cache(None)
def path(last,remaining,start):
 if not remaining:return bool((adj[last]>>start)&1)
 return any(path(j,remaining^(1<<j),start) for j in range(n) if (remaining&adj[last])>>j&1)
full=(1<<n)-1
for d,e in combinations(range(n),2):assert matching(full^(1<<d)^(1<<e))
for d in range(n):
 remain=full^(1<<d);s=(remain&-remain).bit_length()-1
 assert path(s,remain^(1<<s),s)
for i,delta,a in product(range(5),[1,2],A):
 # x'=x+delta e_i, difference word b gives same y_i if b_i=a_i-delta.
 # At least two other indices share both x and y (a_j=b_j).
 nbr=[b for b in A if (b[i]-a[i]+delta)%3==0 and sum(a[j]==b[j] for j in range(5) if j!=i)>=2]
 assert len(nbr)==3
print('PASS 153 fixed-slice perfect matchings after two vertex deletions')
print('PASS all 18 one-deletion fixed-slice Hamilton cycles')
print('PASS 180 directed unit-coordinate cross-slice adjacency degrees exactly three')
