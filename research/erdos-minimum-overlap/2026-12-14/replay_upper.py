"""Stdlib-only exact witness replay; no optimizer or author checker imported."""
import json,hashlib
from fractions import Fraction
from decimal import Decimal,localcontext
from pathlib import Path
data=Path('best_54784.json').read_bytes()
assert hashlib.sha256(data).hexdigest()=='ace4ba078dd8f05d57b62a6217dd932149934cc3b957da03c01988e499d2db09'
p=json.loads(data);n,d,a=p['N'],p['D'],p['H']
assert n==54784 and d==2**50 and len(a)==n
assert all(type(x)==int and 0<=x<=d for x in a)
assert 2*sum(a)==n*d
k=(n*d*d).bit_length();s=(k+7)//8
assert n*d*d<1<<(8*s)
def pack(v):
 return int.from_bytes(b''.join(x.to_bytes(s,'little') for x in v),'little')
Z=(pack(a)*pack(d-x for x in reversed(a))).to_bytes(s*(2*n-1),'little')
top=-1; shifts=[]
for j in range(2*n-1):
 val=int.from_bytes(Z[s*j:s*(j+1)],'little')
 l=n-1-j
 if val>top:top,shifts=val,[l]
 elif val==top:shifts.append(l)
for l in shifts:
 assert sum(a[i]*(d-a[i+l]) for i in range(max(0,-l),min(n,n-l)))==top
b=Fraction(2*top,n*d*d)
ceiling=-(-(10**18*b.numerator)//b.denominator)
assert shifts==[5952]
assert str(b)=='13224609047320360530555638926897635/34723485241451659765797694201659392'
print('validated',len(range(2*n-1)),'shifts; unique maximizing shift:',shifts[0])
print('exact maximum:',b)
print('18-place ceiling: 0.'+str(ceiling))
with localcontext() as ctx:
 ctx.prec=45
 print('decimal:', Decimal(b.numerator)/Decimal(b.denominator))
