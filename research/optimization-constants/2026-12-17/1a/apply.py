import json,sys,shutil
from pathlib import Path
from hashlib import sha256
from struct import unpack,pack
a,b,c=map(Path,sys.argv[1:4])
if a.resolve()==c.resolve():raise ValueError('input and output must differ')
moves=json.loads(b.read_text());last=-1
assert sum(int(d) for i,d in moves)==0 and moves
shutil.copyfile(a,c)
n=a.stat().st_size//8
with c.open('r+b') as f:
 for i,d in moves:
  assert type(i) is int and type(d) is int and last<i<n and d
  f.seek(8*i);h=unpack('<Q',f.read(8))[0]
  assert 0<=h+d<2**63
  f.seek(8*i);f.write(pack('<Q',h+d));last=i
