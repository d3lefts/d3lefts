if not __debug__: raise RuntimeError('Run without -O')
from seed import P,xor,combinations,S
assert len(S)==10969
def dot(x,y):return (x&y).bit_count()%2
Y=[{a for a in range(1,128) if dot(a,g)*dot(a,v)} for g,v in P]
O={3,17,27,31,32,39,49,85,88}
p=[(sum(dot(a,x) for a in O)+2*(dot(119,x)+dot(122,x)))%8 for x in range(128)]
assert all((p[x]-p[x^g]-p[x^v]+p[x^g^v])%8==4 for g,v in P for x in range(128))
sig={a:sum((128+a)<<(8*i) for i,y in enumerate(Y) if a in y) for a in range(1,128)}
n=0; hits=set()
for y in Y:
 assert len(y)==32
 rest=set(sig)-y
 lookup={}
 for j in range(3):
  for e in combinations(rest,j):lookup.setdefault(xor(sig[a] for a in e),[]).append(e)
 for s in combinations(sorted(y),5):
  u=xor(s)
  if u not in y or u<=s[-1]:continue
  n+=1
  for e in lookup.get(xor(sig[a] for a in s+(u,)),[]):
   hits.add(frozenset(s+(u,)+e))
print(n,len(hits))
assert (n,len(hits))==(194432,6)
assert all(len(o)==8 and sum(len(o&y) for y in Y)==16 for o in hits)
import magic_price_certificate
