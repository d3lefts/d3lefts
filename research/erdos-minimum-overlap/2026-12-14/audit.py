from pathlib import Path
import subprocess, json, hashlib, sys
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec=54
def require(c):
    if not c: raise ValueError('verification failed')
def nodup(pairs):
    require(len(dict(pairs))==len(pairs))
    return dict(pairs)
raw=Path(sys.argv[1]).read_bytes()
print('sha256',hashlib.sha256(raw).hexdigest())
obj=json.loads(raw,object_pairs_hook=nodup)
N,D,H=(obj[t] for t in ('N','D','H'))
require(type(N)==type(D)==int and (N,D)==(54784,2**50))
require(type(H)==list and len(H)==N and all(type(h)==int and 0<=h<=D for h in H))
require(2*sum(H)==N*D)
print(N,D,min(H),max(H),sum(H))
out=subprocess.run(['./directed'],input=' '.join(map(str,H)),text=True,capture_output=True,check=True).stdout
s=dict(tuple(map(int,row.split())) for row in out.splitlines())
require(list(s)==list(range(-N,N+1)) and s[N]==s[-N]==0)
print('score list sha256',hashlib.sha256(out.encode()).hexdigest())
k,j=sorted(s,key=s.get,reverse=True)[:2]
v=Fraction(2*s[k],N*D**2)
print('top two shifts',k,j,'unique',s[k]>s[j],'x',Fraction(2*k,N),'S',s[k])
print(v,Decimal(v.numerator)/v.denominator)
print('18-place ceiling units',-(-v*10**18//1))
