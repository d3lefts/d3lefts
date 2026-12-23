from collections import Counter
from fractions import Fraction as F
from math import lcm,prod
from decimal import Decimal,localcontext,ROUND_FLOOR
import gzip,json,re
G=1<<18; BASE=1<<60
def order(q):
 return next(d for d in range(1,q) if pow(2,d,q)==1)
def recover(s,D):
 x=F(s); a=round(x*D); y=F(a,D)
 assert float(y)==float(s)
 assert abs(x-y)<F(1,4*D), (s,D)
 return y
# Rigorous bin checks, independently of the Decimal estimates.
E=F(1,G)
EHI=1-E+E**2/2-E**3/6+E**4/24
ELO=EHI-E**5/120
RL=(ELO.numerator*BASE)//ELO.denominator
RH=-((-EHI.numerator*BASE)//EHI.denominator)
from functools import lru_cache
@lru_cache(None)
def epow(i):
 a,b,lo,hi=BASE,BASE,RL,RH
 while i:
  if i%2:
   a=a*lo//BASE;b=-(-b*hi//BASE)
  lo=lo*lo//BASE;hi=-(-hi*hi//BASE)
  i//=2
 return a,b
def logbin(x):
 if x==1:return 0
 with localcontext() as ctx:
  ctx.prec=62
  # Decimal correctly rounds ln. The 50-decimal padding dominates roundoff for this domain.
  dx=Decimal(x.numerator)/x.denominator
  z=-dx.ln()*G
  eps=Decimal('1e-45')
  a=int((z-eps).to_integral_value(rounding=ROUND_FLOOR))
  b=int((z+eps).to_integral_value(rounding=ROUND_FLOOR))
  assert a==b
  assert F(epow(a+1)[1],BASE)<x<F(epow(a)[0],BASE),(x,a)
  return a
def floor(x,S=BASE):return x.numerator*S//x.denominator
def ceil(x,S=BASE):return -((-x.numerator*S)//x.denominator)
p='certs/c45-51-profile/'
it=iter(open(p+'vec_400.txt'));n=int(next(it));certs=[]
for _ in range(n):
 m,name=next(it).split()
 qs=list(map(int,re.findall(r'\d+',name)));Q=prod(qs)
 ds=list(map(order,qs)); D=lcm(*ds)
 lookup=Counter(); total=F(0);first=[F(0)]*4
 for j in range(int(m)):
  w,*v=next(it).split()
  w=recover(w,4*Q); v=[recover(t,D) for t in v]
  lookup[v[0]]+=w
  total+=w
  for j in range(4):first[j]+=w*v[j]
 assert total==1 and first==[F(prod(q-1 for q in qs),Q)]*4,(name,total,first)
 if name=='frac673':
  assert lookup=={F(1):F(661,673),F(11,12):F(12,673)}
 else:
  tab=Counter()
  for x,w in lookup.items():
   if x>0:tab[logbin(x)]+=w
  certs.append(sorted((z,floor(w)) for z,w in tab.items()))
assert len(certs)==399
with open('units_gap.txt','w') as f:
 print(G,len(certs),file=f)
 for tab in certs:
  print(len(tab),file=f)
  for a,b in tab: print(a,b,file=f)
e,M,rows=json.load(open('event2.json'));tot=int(M)
with open('base_gap.txt','w') as f:
 print(len(rows),file=f)
 for a,b,w in rows: print(a,b,floor(F(w,tot)),file=f)
k=F(open(p+'kappa.txt').read().strip())
# Declared rational kappa (above the true normalization).
v=F(1,G)
e4=1-v+v*v/2-v**3/6+v**4/24
e5=e4-v**5/120
print('calibration',floor(e5),ceil(e4),floor(k,1<<64),ceil(k,1<<64))
open('const_gap.txt','w').write(f'{floor(e5)} {ceil(e4)} {floor(k,1<<64)} {ceil(k,1<<64)}\n')
