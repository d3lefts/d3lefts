from pathlib import Path
from urllib.request import urlopen,Request
from PIL import Image
import hashlib,concurrent.futures,json,time
import numpy as np
P=Path(__file__).resolve().parent/'hadamard';P.mkdir(exist_ok=True)
ORDERS=[2396,2572,2676,2876,2956,3004,3356,3436]
def get(n):
 url=f'https://www.math74.com/Hadamard/{(n-1)//1000:02d}/Hadamard_{n:04d}.png';f=P/f'Hadamard_{n:04d}.png'
 if not f.exists():f.write_bytes(urlopen(Request(url,headers={'User-Agent':'Independent exact mathematical research verification'}),timeout=45).read())
 with Image.open(f) as im:
  assert im.width==im.height and im.width%n==0,(n,im.size); scale=im.width//n
  im=im.convert('RGB');colors=im.getcolors(maxcolors=3);assert colors is not None and len(colors)==2,(n,colors)
  palette=sorted(v for _,v in colors); a=np.asarray(im); mask=np.all(a==palette[0],axis=2); assert np.all(mask|np.all(a==palette[1],axis=2)); blocks=mask.reshape(n,scale,n,scale); decoded=blocks[:,0,:,0]; assert np.all(blocks==decoded[:,None,:,None]); raw=np.packbits(decoded,axis=1,bitorder="big").tobytes()
  assert n%4==0 and len(raw)==n*((n+7)//8)
 rowbytes=(n+7)//8;rows=[int.from_bytes(raw[i:i+rowbytes],'big') for i in range(0,len(raw),rowbytes)]
 assert len(rows)==n
 t=time.monotonic();expected=n//2
 for i,a in enumerate(rows):
  for j,b in enumerate(rows[:i]):
   d=(a^b).bit_count()
   if d!=expected:raise AssertionError((n,i,j,d))
 # Deliberately flip one pixel in an existing row; pairwise spacing must fail.
 altered=rows[0]^(1<<(rowbytes*8-1));assert (altered^rows[1]).bit_count()!=expected
 sha=hashlib.sha256(f.read_bytes()).hexdigest();raw_sha=hashlib.sha256(raw).hexdigest();(P/f'Hadamard_{n:04d}.bits').write_bytes(raw)
 return dict(order=n,png_sha256=sha,packed_sha256=raw_sha,bytes=f.stat().st_size,pairs=n*(n-1)//2,seconds=round(time.monotonic()-t,3),status='VERIFIED',palette=palette,scale=scale,url=url)
if __name__=='__main__':
 with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex, (P/'receipts.jsonl').open('w',buffering=1) as out:
  for result in ex.map(get,ORDERS):print(json.dumps(result),flush=True);out.write(json.dumps(result)+'\n')
