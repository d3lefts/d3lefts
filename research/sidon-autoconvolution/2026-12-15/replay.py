"""Exact coarsen-and-split replay; give optional pinned .gz to run offline."""
import array,gzip,hashlib,json,re,os,sys,subprocess,tempfile,urllib.request
from pathlib import Path
from fractions import Fraction as F
P=Path(__file__).resolve().parent
R=json.loads((P/'RESULTS.json').read_text())
U='https://raw.githubusercontent.com/math-optimization-problems/c1a-sidon-autocorrelation/6e48666980fb0fd65c8fb5dd04ba21a119f833e5/upper-bound-exact/certificate/witness_c1a_N8388608.i64le.gz'
def sha(x):return hashlib.sha256(x).hexdigest()
def need(x,message):
 if not x:raise ArithmeticError(message)
def call(argv,p):
 return subprocess.check_output([str(x) for x in argv],cwd=p,text=True)
def field(t):
 m=re.fullmatch(r'N=(\d+) S=(\d+) M=(\d+) k=(\d+) ties=(\d+)\s*',t)
 need(m is not None,t)
 return tuple(map(int,m.groups()))
if __name__=='__main__':
 need(sys.byteorder=='little','little-endian host required')
 paths=[a for a in sys.argv[1:] if not a.startswith('--')]
 blob=Path(paths[0]).read_bytes() if paths else urllib.request.urlopen(U,timeout=90).read()
 need(sha(blob)==R['upstream_gzip_sha256'],'wrong source gzip')
 raw=gzip.decompress(blob)
 need(sha(raw)==R['upstream_raw_sha256'],'wrong source bytes')
 with tempfile.TemporaryDirectory() as t:
  q=Path(t);(q/'upstream.bin').write_bytes(raw)
  call([sys.executable,P/'apply.py','upstream.bin',P/'patch.json','parent.bin'],q)
  x=(q/'parent.bin').read_bytes();need(sha(x)==R['retarget_start_sha256'],'wrong patched starting witness')
  h=array.array('Q');h.frombytes(x)
  need(len(h)==8388608 and h.itemsize==8,'wrong input size')
  coarse=array.array('Q',(sum(h[i:i+32]) for i in range(0,len(h),32)))
  del h,x,blob,raw
  with (q/'s0.bin').open('wb') as f:coarse.tofile(f)
  call(['cc','-O3',P/'refine_affine.c','-o','split'],q)
  call(['cc','-O3',P/'score_cs.c','-lgmp','-o','gmp'],q)
  call(['cc','-O3','-fopenmp',P/'ntt_parallel.c','-lz','-o','ntt'],q)
  for j,row in enumerate(R['stages'],1):
   src=f's{j-1}.bin';dst=f's{j}.bin'
   call(['./split',src,dst,row['a_numerator'],row['b_numerator'],R['split_denominator']],q)
   need(sha((q/dst).read_bytes())==row['raw_sha256'],'wrong rebuilt witness')
   u=field(call(['./gmp',dst],q));print('GMP stage',j,u,flush=True)
   N,S,M,k,c=u
   n=json.loads(call(['./ntt','--mode','c1a','--format','i64le_raw',dst],q))
   need(n['direct_lag_verified'] and (n['N'],int(n['abs_sum_S']),int(n['max_abs_ck']),n['deciding_lag'])==u[:4],'NTT mismatch')
   need((N,S,M,k,c)==tuple(row[y] for y in ('N','S','M','peak_lag','ties')),'expected values mismatch')
   x=F(2*N*M,S*S)
   need(x==F(row['exact_fraction']) and 0<=F(row['upward_rounded_18'])-x<F(1,10**18),'incorrect rational bound or rounding')
   print('Bound:',row['upward_rounded_18'],'rounded up, all-lag GMP/NTT agree',flush=True)
