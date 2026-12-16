"""Check both exact receipts, the actual input, the deciding sum and upward rounding."""
from pathlib import Path
import array, hashlib, re, sys
from fractions import Fraction as F
assert __debug__ and sys.byteorder=='little'
data=Path('new.i64le').read_bytes()
assert hashlib.sha256(data).hexdigest()=='b9bdb0d2bd14186d602d76b41b929155ae1c70057f5811cdb50011858fbe9508'
w=array.array('q',data)
N,S=len(w),sum(w)
assert N==13107200 and S==224818210567588296312
assert max(max(w),-min(w))<2**55
k=3844621
M=sum(w[i]*w[k-i] for i in range(k+1))
assert M==2798208794857216854117559177661880
for path in ['gmp.txt','ntt.txt']:
 s=Path(path).read_text()
 for field,x in [('N',N),('S',S),('max_abs_c',M)]:
  assert int(re.search('^'+field+r' (-?\d+)',s,re.M)[1])==x
 assert f'argmax {k} sign +1 attaining 1' in s and 'NO' not in s
v=F(2*N*M,S*S)
assert v==F(382048774124505341148850746390102016000,263245978139648280780121651824784962507)
cap=F('1.451299567136535138')
assert cap-F(1,10**18)<v<cap<F('1.451299567137330548')
print('PASS',v,'< 1.451299567136535138')
