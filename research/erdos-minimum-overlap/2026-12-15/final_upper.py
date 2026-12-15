"""Materialize the final rational witness and replay all shifts two ways."""
import array,gzip,hashlib,json,subprocess,re,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent/'upper'
R=json.loads((P/'RESULT.json').read_text())
def require(x,msg):
 if not x:raise ArithmeticError(msg)
def sha(x):return hashlib.sha256(x).hexdigest()
gz=(P/'duet_r8.json.gz').read_bytes()
require(sha(gz)==R['base_gzip_sha256'],'wrong Duet gzip')
raw=gzip.decompress(gz)
require(sha(raw)==R['base_json_sha256'],'wrong Duet JSON')
v=json.loads(raw)
n,d,h=v['N'],v['D'],v['H']
require((n,d,len(h))==(1753088,2**50,1753088),'bad grid')
require(all(type(x) is int and 0<=x<=d for x in h),'bad initial heights')
require(2*sum(h)==n*d,'bad initial mass')
moves=json.loads((P/'delta.json').read_text())
last=-1
for i,z in moves:
 require(type(i) is int and last<i<n and type(z) is int and z!=0,'bad patch')
 h[i]+=z;last=i
require(all(0<=x<=d for x in h) and sum(z for i,z in moves)==0,'infeasible moves')
for i,z in json.loads((P.parent/'extra.json').read_text()):
 require(type(i) is int and 0<=i<n and type(z) is int,'invalid additional move')
 h[i]+=z
require(all(0<=x<=d for x in h) and 2*sum(h)==n*d,'infeasible final witness')
R.update(k_samar=504036,numerator='423187489303478974405944337357078044',upper_rounded='0.380854886794216462',final_json_sha256='73b5e9586a21a1d12405513c5e452a2d3470ec4ad2cb2e571276061c8cbdc8d7')
lineage='NIGHTFALL / Duet round 8, refined by Dot fixed-grid exact-scanned transfers. Derived from Samar Sam2026l (9bd3e7f) and Lee2026b; upstream MIT notices retained. Additional NIGHTFALL integer transfers, 15 December 2026.'
payload=(json.dumps(dict(N=n,D=d,H=h,lineage=lineage),separators=(',',':'))+'\n').encode()
require(sha(payload)==R['final_json_sha256'],'wrong final witness')
a=array.array('Q',h);require(a.itemsize==8 and sys.byteorder=='little','requires little-endian 64-bit heights')
with tempfile.TemporaryDirectory() as t:
 q=Path(t)
 (q/'witness.json').write_bytes(payload)
 with (q/'witness.bin').open('wb') as f:a.tofile(f)
 subprocess.run(['cc','-O3',str(P/'verify_gmp.c'),'-lgmp','-o',str(q/'gmp')],check=True)
 subprocess.run(['cc','-O3',str(P/'verify_ntt_crt.c'),'-o',str(q/'ntt')],check=True)
 for command,pattern in [
   (['gmp','witness.bin',str(n),str(d)],r'k=([+-]?\d+) ties=(\d+) T=(\d+)'),
   (['ntt','witness.json'],r'best_k=([+-]?\d+) \(ties=(\d+)\) \| maxT=(\d+)')]:
  ans=subprocess.check_output([str(q/command[0]),str(q/command[1]),*command[2:]],text=True)
  print(ans.strip(),flush=True)
  m=re.search(pattern,ans);require(m is not None,'unexpected verifier output')
  require(tuple(map(int,m.groups()))==(R['k_samar'],1,int(R['numerator'])),'maximum mismatch')
 den=n*d*d//2;top=int(R['numerator'])
 require(str(den)==R['denominator'],'wrong denominator')
 step=(top*10**18+den-1)//den
 rounded=f'{step//10**18}.{step%10**18:018d}'
 require(rounded==R['upper_rounded'],'wrong ceiling')
 if len(sys.argv)==2:Path(sys.argv[1]).write_bytes(payload)
 print('Exact upper bound:',rounded,'rounded up; all',2*n-1,'interior grid shifts.')
