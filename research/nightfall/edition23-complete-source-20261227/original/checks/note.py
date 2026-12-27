import pymupdf as f
d=f.open("build/NIGHTFALL_The_Cost_of_One_More_Erasure_23.pdf")
assert len(d)==7
for i,p in enumerate(d,1):
    assert p.get_pixmap().width>0 and len(p.get_text())>1000
    for lk in p.get_links():assert lk['kind']==2 or 0<=lk['page']<len(d)
body=" ".join(p.get_text() for p in d)
assert "Proposition 6" not in body
assert "Theorem 20" in body
print('PASS standalone note, 7 pages, text and destinations')
