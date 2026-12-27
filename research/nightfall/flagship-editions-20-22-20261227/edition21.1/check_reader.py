"""Validate every internal page, retained annotation destination and manuscript page."""
from pathlib import Path
import csv,sys,os,json,re
from collections import Counter
import pymupdf as f
os.chdir(Path(__file__).parent)
if not __debug__:raise SystemExit('Assertions required')
out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('build')
d=f.open(out/'NIGHTFALL_Integrated_Reader_21.pdf');s=f.open(out/'NIGHTFALL_What_a_Record_Preserves_21.pdf')
data=list(csv.DictReader(open('tables/register.csv')))
zen={r['link'] for r in data}
assert len(data)==len(zen)==17 and len(s)==26 and len(d)==779
def links(p,n,inc=0):
 bag=Counter()
 for u in p.get_links():
  assert u['kind'] in (1,2,4),(p.number,u)
  if u['kind']==2:bag[u['uri']]+=1
  else:
   assert 0<=u['page']<n,(p.number,u)
   bag[u['page']+inc]+=1
 return bag
def pix(p,z):
 m=p.get_pixmap(matrix=f.Matrix(z,z),alpha=False,annots=False)
 return m.width,m.height,m.digest
for doc in (s,d):
 z=set()
 n=0
 for p in doc:
  v=links(p,len(doc));n+=sum(v.values())
  if p.number<26:z.update(k for k in v if k in zen)
 assert z==zen,zen-z
 for a,b,c in doc.get_toc():
  assert 1<=c<=len(doc)
 print('PASS',len(doc),'pages,',len(doc.get_toc()),'outline entries,',n,'links,',len(z),'Zenodo records')
for r in data:
 x=int(r['reader_from']); y=int(r['reader_to'])
 assert 26<x<=y<=len(d)
 assert x-1 in links(d[24],len(d))
 assert r['link'] in links(d[24],len(d))
 assert r['link'] in links(s[24],len(s))
 print('Matched',r['entry'],r['record'],x,y)
for p in range(len(s)):
 assert pix(d[p],1)==pix(s[p],1)
sources=['materials/NIGHTFALL_Complete_Reader_20.pdf']+[r['manuscript'] for r in data if r['manuscript'].startswith('papers/')]+['materials/NIGHTFALL_3adic_Priority.pdf','materials/NIGHTFALL_Future_Observation_Priority.pdf']
off=len(s);got=0
for name in sources:
 src=f.open(name)
 for i,pg in enumerate(src):
  dst=d[off+i]
  valid1=links(pg,len(src),off);valid2=links(dst,len(d))
  assert valid1==valid2,(name,i,valid1-valid2,valid2-valid1)
  got+=sum(valid1.values())
  assert pg.get_text()==dst.get_text(),(name,i,'text mismatch')
  assert pix(pg,.6)==pix(dst,.6),(name,i,'raster mismatch')
 off+=len(src)
 print('PASS',len(src),'pages from',name)
assert off==len(d)
print('PASS',off-len(s),'retained pages with text and raster checks,',got,'retained destinations by page or URL')

