"""Inspect navigation and labels of the included monograph with PyMuPDF."""
import sys,fitz,re
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parents[1]
doc=fitz.open(sys.argv[1] if len(sys.argv)>1 else root/'Conditional_Realism_18.pdf')
pages=[p.get_text() for p in doc]
assert all('??' not in s and '\ufffd' not in s and len(s)>100 for s in pages)
entries=doc.get_toc()
assert all(1<=e[2]<=len(doc) for e in entries)
section_pages={re.match(r'^(\d+|[A-D]) ',e[1])[1]:e[2] for e in entries
               if re.match(r'^(\d+|[A-D]) ',e[1])}
assert set(section_pages)==set(map(str,range(1,27)))|set("ABCD")
checked=0
for p in doc:
    for a in p.get_links():
        if a['kind']==fitz.LINK_URI:
            assert a['uri'].startswith(('http://','https://'))
        else:
            assert 'page' in a and 0<=a['page']<len(doc),a
            checked+=1
for lbl,n in section_pages.items():
    assert any(x.get('page',-1)==n-1 for x in doc[1].get_links()),lbl
print('PASS',len(doc),'pages,',len(entries),'outline nodes,',checked,'internal links, all 30 section targets on contents page')
for target in ['Theorem 16.3','Theorem 18.1','Theorem 19.1','Theorem 19.3','Corollary 26.1']:
    matches=[j for j,t in enumerate(pages,1) if target in t]
    print(target, 'occurrences on',matches)
    assert matches

note = fitz.open(Path(doc.name).parent/'Sharp_Time_Compatibility.pdf')
assert len(note)==9
local=0
for p in note:
    assert len(p.get_text())>300 and '??' not in p.get_text()
    for link in p.get_links():
        if link['kind']==fitz.LINK_URI:
            assert link['uri'].startswith(('https://','http://'))
        else:
            assert 0<=link.get('page',-1)<len(note)
            local+=1
assert 'Theorem 1.1' in note[1].get_text()
assert 'Lemma 1.2' in note[2].get_text()
assert 'Theorem 1.3' in note[5].get_text()
for master in ['Sharp_Time_Compatibility.tex','Conditional_Realism_18.tex']:
    src=(root/master).read_text()
    assert r'\input{tex/wave}' in src and r'\input{tex/wavecontrols}' in src
print('PASS note',len(note),'pages,',local,'internal links and common proof sources')
