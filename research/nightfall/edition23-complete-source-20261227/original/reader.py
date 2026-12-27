"""Build the collected reader, resolving named destinations into absolute PDF pages."""
from pathlib import Path
import pymupdf as f
import os,csv,re,shutil
os.chdir(Path(__file__).resolve().parent)
if not __debug__:raise RuntimeError('Enable assertions')
out=Path('build');out.mkdir(exist_ok=True)
title=out/'NIGHTFALL_Recovery_Optimization_and_Certification_23.pdf'
shutil.copy2('manuscript/Main.pdf',title)
srcs=[f.open(x) for x in (title,'H/NIGHTFALL.pdf','retained/NIGHTFALL_Integrated_Reader_21.pdf')]
assert list(map(len,srcs))==[62,4,779]
dest=f.open()
for src in srcs:dest.insert_pdf(src,links=False)
toc=[]
for src,off,title in zip(srcs,(0,62,66),('23   /   Recovery, Optimization, and Certification','H   /   Universal arithmetic recovery','Research archive   /   Editions 21.1 and 20, studies and publications')):
 toc.append([1,title,off+1])
 for level,name,p in src.get_toc():
  assert 1<=p<=len(src)
  if off==0 and p==1 and level==1:name="Opening and reading guide"
  if off==62 and p==1 and level==1:continue
  toc.append([level+(0 if off==62 else 1), name, p+off])
 for i,original in enumerate(src):
  target=dest[off+i]
  for link in original.get_links():
   spec={'from':link['from']}
   if link['kind']==2:spec.update(kind=f.LINK_URI,uri=link['uri'])
   else:
    assert link['kind'] in (1,4) and 0<=link['page']<len(src)
    spec.update(kind=f.LINK_GOTO,page=off+link['page'],to=f.Point(0,0))
   target.insert_link(spec)
for page,expected in ((61,17),(62,14)):
 pg=dest[page-1];a=[]
 for x,y,u,v,t,*_ in pg.get_text('words'):
  if re.fullmatch('[0-9]{2,3}–[0-9]{2,3}',t) and x>360:
   a.append(int(t.split('–')[0]))
   pg.insert_link({'kind':f.LINK_GOTO,'from':f.Rect(x-4,y-1,u+4,v+1),'page':a[-1]-1,'to':f.Point(0,0)})
 assert len(a)==expected,(page,a)
dest.set_toc(toc,collapse=1)
dest.set_metadata({'title':'NIGHTFALL | Recovery, Optimization, and Certification | Collected reader 23','author':'Devin J. Wright | NIGHTFALL Research','subject':'Distinguishability and the cost of evidence'})
dest.save(out/'NIGHTFALL_Collected_Reader_23.pdf',garbage=2,deflate=True)
print('Built',len(dest),'pages with',len(toc),'outline entries')

