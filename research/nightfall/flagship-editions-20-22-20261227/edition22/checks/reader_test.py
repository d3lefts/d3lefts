from pathlib import Path
from collections import Counter
import csv,os,re,sys
import pymupdf as f
if not __debug__:raise RuntimeError('Assertions required')
os.chdir(Path(__file__).resolve().parents[1])
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path("build")
cd=f.open(base/"NIGHTFALL_Collected_Reader_22.pdf")
d=f.open(base/"NIGHTFALL_Recovery_Optimization_and_Certification_22.pdf")
assert len(d)==42 and len(cd)==825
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
 assert r['link'] in targets(d[40],len(d)) and r['link'] in targets(cd[40],len(cd))
 assert r['reader_from']+'–'+r['reader_to'] in d[40].get_text()
 assert int(r['reader_from']) in targets(cd[40],len(cd))
assert list(sorted(pubpages))==sorted([557,581,595,611,632,645,655,668,699,720,382,415,274,263,736,742,774])
print('PASS 17 publication links and crosswalk')
off=0
for src in [d,f.open('H/NIGHTFALL.pdf'), f.open('retained/NIGHTFALL_Integrated_Reader_21.pdf')]:
 n=0
 for i,p in enumerate(src):
  v=cd[off+i]
  a,b=targets(p,len(src),off),targets(v,len(cd))
  if i+off==40:a.update(pubpages)
  if i+off==41:a.update([43,47,73,113,133,220,263,323,382,427,436,527,557,805])
  assert a==b,(i+1+off,a-b,b-a)
  n+=sum(b.values())
  assert p.get_text()==v.get_text(),('text',off+i+1)
  z=1.1 if not off else .6
  assert pix(p,z)==pix(v,z),('image',off+i+1)
 print('PASS',len(src),'source pages matching text, rendered pages and',n,'destinations',flush=True)
 off+=len(src)
assert off==825

