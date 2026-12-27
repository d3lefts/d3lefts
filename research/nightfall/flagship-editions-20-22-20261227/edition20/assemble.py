"""Build the edition 20 reader from its editable opening and thirteen preserved studies.
Python 3.12 and PyMuPDF 1.26.6. Adapted from the edition 19 assembly script.
"""
from pathlib import Path
import fitz, hashlib, collections, csv, shutil,re
if not __debug__:raise RuntimeError('Enable assertions')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def table(path):
    with open(path,encoding='utf8')as f:return list(csv.reader(f,delimiter='\t'))
def write(path,rows):
    with open(path,'w',encoding='utf8')as f:csv.writer(f,delimiter='\t',lineterminator='\n').writerows(rows)
base19=Path('inputs/NIGHTFALL_19')
master=Path('volumes/NIGHTFALL_Complete_Reader_20.pdf')
lead=master.with_name('NIGHTFALL_Determination_Under_Evolution_20.pdf')
master.parent.mkdir(exist_ok=True)
Path('evidence').mkdir(exist_ok=True)
shutil.copyfile('paper/Main.pdf',lead)
short=['Missing correlation','Three experiments','Search costs','Large powers','Edit ideals','Recovery','Logical qubit','Branching and magic','Tensor codes','Spatial and wave actions','Material clocks']
papers=[('G','Main text','Determination Under Evolution',lead)]
data=table(base19/'Evidence/Study_index.tsv')
for label,row in zip(short,data[2:],strict=True):
    key,title,a,b,n,path,sha=row
    assert digest(base19/path)==sha
    papers.append((key,label,title,base19/path))
for key,s,shortname,title in [('A','Observation_Basis','Observation basis','How many operations generate a record?'),('B','3adic_Composition','Three-adic composition','Three-adic composition')]:
    papers.append((key,shortname,title,Path('inputs/NIGHTFALL_'+s+'/NIGHTFALL_'+s+'.pdf')))
reader=fitz.open()
outline=[];index=[];base={};refs=[];origin=[]
for key,short,title,path in papers:
    doc=fitz.open(path)
    start=len(reader)
    base[key]=start
    index.append([key,title,start+1,start+len(doc),len(doc),path.as_posix(),digest(path)])
    outline.append([1,('20' if key=='G' else key)+'   /   '+title,start+1])
    for lev,label,num in doc.get_toc():
        assert 1<=num<=len(doc)
        outline.append([lev+1,label,start+num])
    if key=='G':
        assert len(doc)==len(doc.get_toc())==40
        assert [a[2]for a in doc.get_toc()]==list(range(1,41))
        reader.insert_pdf(doc,links=False)
        for w in doc[39].get_text('words'):
            if w[0]<72 and w[4] in {a[0]for a in papers[1:]}:
                loc=fitz.Rect(62,w[1]-3.5,533,w[3]+3.5)
                refs.append((39,loc,(w[4],1),0))
        assert len(refs)==13
    for j,p in enumerate(doc):
        w,h=p.rect.width,p.rect.height
        origin.append((path,j,h))
        if key!='G':
            q=reader.new_page(width=w,height=h+20)
            q.show_pdf_page(p.rect,doc,j)
            q.draw_rect((0,h,w,h+20),color=None,fill=(.918,.958,.954))
            def label(x,s,b=False):
                q.insert_text((x,h+13.2),s,fontname='hebo' if b else 'helv',fontsize=8.2,color=(.03,.32,.33))
            label(22,'<   PROOF INDEX',True)
            label(128,'NIGHTFALL    /    '+key+'    '+short.upper()+'    /    '+str(j+1)+' OF '+str(len(doc)))
            label(w-86,'READER    '+str(start+j+1),True)
            refs.append((start+j,fitz.Rect(8,h,119,h+20),('G',40),0))
        for l in p.get_links():
            kind=l['kind']
            if kind==fitz.LINK_URI:
                uri=l['uri'];assert 'reader.invalid' not in uri
                refs.append((start+j,l['from'],uri,0))
            elif kind in (fitz.LINK_GOTO,fitz.LINK_NAMED):
                assert 0<=l['page']<len(doc)
                y=l['to'].y
                if kind==fitz.LINK_NAMED:y=doc[l['page']].rect.height-y
                refs.append((start+j,l['from'],(key,l['page']+1),max(0,min(h-40,y-16))))
            else:raise ValueError(l)
    doc.close()
assert len(reader)==484
lens={r[0]:r[4] for r in index}
dynamic=collections.defaultdict(list)
for src,box,target,y in refs:
    if isinstance(target,tuple):
        k,n=target
        assert k in lens and 1<=n<=lens[k]
        event=dict(kind=fitz.LINK_GOTO,page=base[k]+n-1,to=fitz.Point(0,y))
    else:event=dict(kind=fitz.LINK_URI,uri=target)
    event['from']=box
    dynamic[src].append(event)
for n,links in dynamic.items():
    page=reader[n]
    for link in links:page.insert_link(link)
reader.set_toc(outline,collapse=1)
reader.set_metadata({'title':'Determination Under Evolution | NIGHTFALL 20 | Complete reader','author':'Devin J. Wright','subject':'The Price of a Future Observation and collected studies. 26 December 2026.'})
reader.save(master,deflate=True,garbage=3,no_new_id=True)
reader.close()
write('evidence/Study_index.tsv',[data[0]]+index)
with fitz.open(master) as doc:
    print(len(doc),'pages,',len(doc.get_toc()),'bookmarks')
    counts=collections.Counter()
    for n,p in enumerate(doc):
        links=p.get_links()
        assert len(links)==len(dynamic[n]),(n,len(links),len(dynamic[n]))
        for l,ref in zip(links,dynamic[n]):
            assert l['kind']==ref['kind']
            if l['kind']==fitz.LINK_URI:
                assert l['uri']==ref['uri']
                counts['external links']+=1
            else:
                assert l['page']==ref['page']
                counts['internal links']+=1
        if n>=40:assert links[0]['page']==39
        if n==39:
            assert [l['page']for l in links[:13]]==list(base.values())[1:]
            text=p.get_text().replace('–','-').replace('−','-')
            for k,title,a,b,*_ in index[1:]:assert str(a)+'-'+str(b) in text,(k,text[-100:])
    print(dict(counts))
    for k,title,first,last,num,path,sha in index:print(k,first,last,title)
    print('PASS 13 index links, 444 return links, ranges and internal link targets')
    for k,title,first,last,num,path,sha in index:
        with fitz.open(path)as original:
            for num0,p in enumerate(original):
                pdfpage=doc[first-1+num0]
                s=p.get_text().split(); t=pdfpage.get_text().split()
                assert s==t[:len(s)],(k,num0,len(s),len(t))
    print('PASS original text on all 484 pages after whitespace normalization')
old=table(base19/'Evidence/Claim_index.tsv')
rows=[['Key','Study','Local pages','Reader pages','Statement','Location and assumptions','Source register']]
for row in old[1:]:
    k,st,loc,prev,claim,scope,*more=row
    if st=='G':
        rows.append([k,'19 guide',loc,'Original archive',claim,scope,'NIGHTFALL_19/Evidence/Claim_index.tsv']);continue
    gl=re.sub(r'\d+',lambda m:str(int(m[0])+base[st]),loc)
    rows.append([k,st,loc,gl,claim,scope,'NIGHTFALL_19/Evidence/Claim_index.tsv'])
for k,p,claim,scope,src in [
 ('20A','4-7','Scalar prediction and damage','Independent norm balls and deterministic labels','Main text and Price.lean'),
 ('20B','8-9','Static square','Arbitrary input, independent trace-distance errors','Study 00'),
 ('20C','10-11','54 surviving triples','One unconditional intervention at known phase','Future Observation cert.json'),
 ('20D','12-16','Full price curve','One later choice, exact clean reports, arbitrary replacements','thresholds.json and both checkers'),
 ('20E','17-20','Backward support and prices','Fixed words, adaptive trees, joint events','Future Observation audit'),
 ('20F','21','73 choices','Exact L or error below 1/36','Future Observation messages.py'),
 ('20G','22','Finite label instructions','Resource-dependent minima','Study A'),
 ('20H','23-25','Trit codes, instrument and phase','Open slots, reset and sufficient compiler regime','Study B and phase audit'),
 ('20I','26','All channels','Scalar mean for all finite channels or a dense family','Main text'),
 ('20J','27-30','Information and recovery','Code promises, scalar costs, directed traffic','Studies 00 to 08 and 10'),
 ('20K','31-36','Physical comparison','Regularity and representation hypotheses','Studies 09 and 10'),
 ('20L','37','Positive noise margins','Sufficient regions with increased tolerance','stability.py')]:
    rows.append([k,'G',p,p,claim,scope,src])
write('evidence/Claim_index.tsv',rows)
print('PASS',len(rows)-1,'cross-referenced claims')

