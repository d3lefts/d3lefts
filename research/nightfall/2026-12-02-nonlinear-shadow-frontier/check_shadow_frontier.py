"""Exact author-side certificate replay; Python 3.10+ standard library only."""
from itertools import product
from math import lcm
from fractions import Fraction as F
from hashlib import sha256
N=1<<16
# Direct coefficient expansion, no earlier rank-ball code imported.
R={sum(int(all((a>>j)&1 for a,j in zip(f,idx)))<<i for i,idx in enumerate(product(range(2),repeat=4))) for f in product((1,2,3),repeat=4)}
assert len(R)==81
B={0};balls=[B]
for k in range(6):
 B=B|{u^v for u in B for v in R};balls.append(B)
assert list(map(len,balls))==[1,82,2350,24094,61624,65512,65536]
# Generate GL(2,2)^4 and adjacent factor swaps, with exact bit maps.
maps=[]
for j in range(4):
 d=1<<j;hi=sum(1<<i for i in range(16) if i&d);lo=65535^hi
 maps.extend([lambda x,d=d,hi=hi,lo=lo:((x&hi)>>d)|((x&lo)<<d),lambda x,d=d,hi=hi:x^((x&hi)>>d)])
for j in range(3):
 perm=[i^((1<<j)|(1<<(j+1))) if ((i>>j)^(i>>(j+1)))&1 else i for i in range(16)]
 maps.append(lambda x,perm=perm:sum(((x>>i)&1)<<v for i,v in enumerate(perm)))
O={};seen=set()
for x in range(N):
 if x in seen:continue
 Q=[x];seen.add(x)
 for y in Q:
  for m in maps:
   z=m(y)
   if z not in seen:seen.add(z);Q.append(z)
 O[x]=Q
assert len(O)==30 and len(seen)==N
for k in (3,4,5):
 assert all(all((x in balls[k])==(a in balls[k]) for x in Q) for a,Q in O.items())
# Rational primal Fourier coefficients, and dual total weights by orbit.
C={3:({278:'113/1410',360:'6/235',1632:'313/4230',1633:'1/2115',1634:'-2/705',1643:'8/705',1650:'16/2115',1656:'-1/423',1712:'143/4230',1713:'-1/470',5736:'-1/1410',5737:'1/1410',5761:'1/1410',5763:'5/846',5771:'-4/2115',27581:'173/1410'}, {1:'4029/235',6:'4782/235',22:'1082/235',24:'8256/235',300:'360/47',360:'792/235',384:'2136/235',386:'3864/235',406:'224/235',1634:'84/235',1643:'396/235',1650:'792/235',1656:'696/235',1713:'1968/235',5736:'8/235',5737:'24/235',5761:'64/47'}, F(31488,235)),4:({1643:'13/9036',5736:'-13/1004',5737:'23/4016',5761:'97/12048',27581:'-109/6024'},{1:'1251/251',278:'330/251',1634:'312/251',5736:'216/251',6383:'392/251'},F(2752,251)),5:({27581:'1/8'},{1:'3'},F(4))}
def walsh(a):
 a=a.copy();h=1
 while h<N:
  for i in range(0,N,2*h):
   for j in range(i,i+h):u,v=a[j],a[j+h];a[j],a[j+h]=u+v,u-v
  h*=2
 return a
for k,(pr,du,opt) in C.items():
 p={a:F(c) for a,c in pr.items()};q={a:F(c)/len(O[a]) for a,c in du.items()}
 den=lcm(*(v.denominator for v in p.values()));a=[0]*N;a[0]=den
 for rep,v in p.items():
  for x in O[rep]:assert x not in balls[k];a[x]=int(den*v)
 f=walsh(a);assert min(f)>=0 and sum(f)==N*den and F(f[0],den)==opt
 assert max(f)==f[0] # equality plus certified upper below
 den2=lcm(*(v.denominator for v in q.values()));y=[0]*N
 for rep,v in q.items():
  assert v>=0
  for x in O[rep]:y[x]=int(den2*v)
 z=walsh(y);assert all(z[x]==-den2 for x in range(N) if x not in balls[k]);assert 1+F(z[0],den2)==opt
 # Independent direct certificate: E_y f>=0 gives f(0)<=1+sum y.
 print('k',k,'max density',opt,'max atom',opt/N,'primal denominator',den,'dual denominator',den2)
# Orbit-free distance-five code certificate (any code can be translated to contain 0).
C4=sorted(set(range(N))-balls[4]);S=set(C4);n=len(S);assert n==3912
adj=[sum(1<<j for j in range(i+1,n) if x^C4[j] in S) for i,x in enumerate(C4)]
E=sum(x.bit_count() for x in adj);T=0
for i,A in enumerate(adj):
 while A:
  b=A&-A;j=b.bit_length()-1;A^=b;Q=adj[i]&adj[j]
  while Q:
   c=Q&-Q;k=c.bit_length()-1;Q^=c;T+=1
   assert not (adj[i]&adj[j]&adj[k])
assert (E,T)==(490560,1678112)
H=(0,1643,51069,49430);assert H[1]^H[2]==H[3]
assert all(x^y in S for x,y in product(H,repeat=2) if x!=y)
assert sha256(b''.join(x.to_bytes(2,'little') for x in C4)).hexdigest()=='eb3f5c82fd9121ccdcfbe3a8cb4748fb5a316d3e6826b4e4b84590efd8cd41e3'
print('rank-distance-five optimum cardinality=4; edges',E,'triangles',T,'four-cliques=0')
print('PASS')
