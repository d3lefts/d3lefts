"""Validate the delivered v5 against the reference rebuild and optional v4."""
import csv,sys,hashlib,re,fitz
from collections import Counter
from pathlib import Path
base=Path(sys.argv[1])
def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
stored=fitz.open(sys.argv[2])
rebuilt=fitz.open(next(base.glob('*v5.pdf')))
for f,tag in [(stored,'DISTRIBUTED'),(rebuilt,'BUILT')]:
    sha=digest(f.name)
    assert sha==(base/(tag+'_PDF.sha256')).read_text().split()[0]
    print(tag,sha)
assert len(stored)==len(rebuilt)==144
assert stored.get_toc()==rebuilt.get_toc()
def links(p):
    return [(k['kind'],tuple(k['from']),k.get('uri'),k.get('page'),str(k.get('to'))) for k in p.get_links()]
L=Counter()
for i,(a,b) in enumerate(zip(stored,rebuilt),1):
    assert a.get_pixmap().digest==b.get_pixmap().digest
    assert a.get_text()==b.get_text() and links(a)==links(b)
    assert '??' not in a.get_text() and '\ufffd' not in a.get_text()
    if i>1: assert a.get_text().rstrip().splitlines()[-1]==str(i)
    for typ,box,uri,dest,to in links(a):
        if uri: L['external']+=1
        else:
            assert 0<=dest<len(stored)
            L['internal']+=1
print('Identical text, page renderings at 72 dpi, and link objects on 144 pages',dict(L))
toc=stored.get_toc()[4:]
sections=list(csv.DictReader((base/'sections.csv').open()))
assert [int(r['v5_page']) for r in sections]==[t[2] for t in toc]==[k['page']+1 for p in (stored[2],stored[3]) for k in p.get_links()]
print(len(toc),'section/part/reference destinations and contents targets confirmed')
rows=list(csv.DictReader((base/'results.csv').open()))
issues=[]
for r in rows:
    text=' '.join(stored[int(r['v5_page'])-1].get_text().split())
    if not re.search(r'\b'+r['kind'].title()+r'\s*'+re.escape(r['number'])+r'\b',text):
        issues.append((r['kind'],r['number'],r['v5_page']))
print('Numbered entries',len(rows),'page-location exceptions',issues)
if len(sys.argv)>3:
    old=fitz.open(sys.argv[3])
    assert old[0].get_pixmap().digest==stored[0].get_pixmap().digest
    assert [t[:2] for t in old.get_toc()[4:]]==[t[:2] for t in toc]
    print('Original cover and all numbered section bookmarks retained')
print('Bibliography entries',len(re.findall(r'\\bibitem\{',(base/'paper'/'refs.tex').read_text())))
assert not issues
