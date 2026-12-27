from pathlib import Path
from collections import Counter
import csv,os,re,sys
import pymupdf as f
if not __debug__:raise RuntimeError('Assertions required')
os.chdir(Path(__file__).resolve().parents[1])
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path("build")
cd=f.open(base/"NIGHTFALL_Collected_Reader_23.pdf")
d=f.open(base/"NIGHTFALL_Recovery_Optimization_and_Certification_23.pdf")
assert len(d)==62 and len(cd)==845
pubs=list(csv.DictReader(open('tables/publications.csv')))
def targets(pg,n,shift=0):
 t=Counter()
 for a in pg.get_links():
  assert a['kind'] in (1,2,4)
  if a['kind']==2:t[a['uri']]+=1
  else:
   assert 0<=a['page']<n
   t[a['page']+1+shift]+=1
 return t
def pix(pg,z):
 m=pg.get_pixmap(matrix=f.Matrix(z,z),annots=False)
 return m.width,m.height,m.digest
for vol in [d,cd]:
 for lvl,n,pg in vol.get_toc():assert 1<=pg<=len(vol)
 print('PASS',len(vol),'pages and',len(vol.get_toc()),'outline entries')
assert len(pubs)==17 and len({r['link'] for r in pubs})==17
pubpages=[int(r['reader_from']) for r in pubs]
for r in pubs:
 assert r['link'] in targets(d[60],len(d)) and r['link'] in targets(cd[60],len(cd))
 assert r['reader_from']+'–'+r['reader_to'] in d[60].get_text()
 assert int(r['reader_from']) in targets(cd[60],len(cd))
assert list(sorted(pubpages))==sorted([577,601,615,631,652,665,675,688,719,740,402,435,294,283,756,762,794])
print('PASS 17 publication links and crosswalk')
off=0
for src in [d,f.open('H/NIGHTFALL.pdf'), f.open('retained/NIGHTFALL_Integrated_Reader_21.pdf')]:
 n=0
 for i,p in enumerate(src):
  v=cd[off+i]
  a,b=targets(p,len(src),off),targets(v,len(cd))
  if i+off==60:a.update(pubpages)
  if i+off==61:a.update([63,67,93,133,153,240,283,343,402,447,456,547,577,825])
  assert a==b,(i+1+off,a-b,b-a)
  n+=sum(b.values())
  assert p.get_text()==v.get_text(),('text',off+i+1)
  z=1.1 if not off else .6
  assert pix(p,z)==pix(v,z),('image',off+i+1)
 print('PASS',len(src),'source pages matching text, rendered pages and',n,'destinations',flush=True)
 off+=len(src)
assert off==845

