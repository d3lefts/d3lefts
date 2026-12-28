"""Compare Volume I with the earlier registers.
Optional arguments supply extracted v6, v5 and v4 paper directories, in that order.
"""
from pathlib import Path
import hashlib, json, re, sys
from collections import Counter

root=Path(__file__).resolve().parent
def signature(s):
    # Normalize only the recorded typesetting choices.
    s=re.sub(r'\\(?:allowbreak|noindent|smallskip|medskip|displaystyle)\b','',s)
    s=re.sub(r'\\(?:Needspace|needspace)\{[^{}]+\}','',s)
    s=re.sub(r'\\[()\[\]]|\$',r'$',s)
    s=re.sub(r'\s+','',s)
    return hashlib.sha256(s.encode()).hexdigest()

def collect(path):
    def load(name):
        if name in ('front','layout'): return ''
        t=(path/(name+'.tex')).read_text(encoding='utf8')
        return re.sub(r'\\input\{([^{}]+)\}',lambda x:load(x[1]),t)
    t=load('main')
    results={}
    evidence={}
    sections=re.split(r'\\section(?:\[[^\]]*\])?\{',t)[1:]
    assert len(sections) in (49,50)
    for j,sec in enumerate(sections,1):
        section=str(j) if j<=42 else chr(65+j-43)
        patterns=r'\\begin\{(theorem|lemma|proposition|corollary|example)\}|\\res\{(\w+)\}\{([^{}]+)\}'
        for i,m in enumerate(re.finditer(patterns,sec),1):
            name=section+'.'+str(i)
            if m[1]:
                typ=m[1]
                tok=r'\end{'+typ+'}'
                stop=sec.index(tok,m.end())+len(tok)
            else:
                typ=m[2].lower()
                if m[3]=='18':
                    stop=sec.index(r'\]',m.end())+2
                elif m[3]=='18.1':
                    stop=sec.index('direct proof.',m.end())+len('direct proof.')
                elif m[3]=='universal':
                    stop=sec.index('\n',m.end())
                else:
                    stop=sec.index(r'\pf',m.end())
                    pfend=sec.index(r'\qedx',stop)
                    evidence['manual '+name]=signature(sec[stop:pfend])
            results[name]=[typ,signature(sec[m.start():stop])]
    for what,key in [('proof','proof'),('equation','equation'),('align','align')]:
        pat=r'\\begin\{'+what+r'\}(.*?)\\end\{'+what+r'\}'
        for i,m in enumerate(re.finditer(pat,t,re.S),1):
            evidence[key+' '+str(i)]=signature(m[1])
    numbered={v for k,v in evidence.items() if k.startswith('manual ')}
    extras=[signature(s) for s in re.findall(r'\\pf\b.*?(?=\\qedx\b)',t,re.S)
            if signature(s) not in numbered]
    for i,item in enumerate(extras,1):
        evidence['additional '+str(i)]=item
    # Check full technical appendices including text outside proof environments.
    for name in ['integral_proof','five_proof','power_proof','intervention_proof','noise_proof','cone','refs']:
        evidence[name]=signature(load(name))
    if len(sections)==50:
        for name in ['edits','editproof','editpairs','editendpoints','editlayers','editomega','editsizes']:
            evidence[name]=signature(load(name))
    keys=sorted(re.findall(r'\\(?:label|bibitem)\{([^{}]+)\}',t))
    return dict(statements=results,proofs_and_equations=evidence,anchors=keys)

def verify(x,y):
    for k in ('statements','proofs_and_equations'):
        changed=[name for name in set(x[k])|set(y[k]) if x[k].get(name)!=y[k].get(name)]
        if changed:raise SystemExit(f'Difference in {k} {changed}')
    if x['anchors']!=y['anchors']:
        raise SystemExit('Label or bibliographic key mismatch')
    print('Match',dict(Counter(a[0] for a in x['statements'].values())))
    print('Proof and equation checks',dict(Counter(k.split()[0] for k in x['proofs_and_equations'])))
    print('Explicit labels and bibliographic keys',len(x['anchors']))

def transition(a,b,n,amended,added):
    f,g=a['statements'],b['statements']
    if not (f.keys()<=g.keys() and all(f[k][0]==g[k][0] for k in f)):
        raise SystemExit('Missing identifier or changed statement type')
    if {k:g[k][0] for k in g.keys()-f.keys()}!=added:
        raise SystemExit('Unexpected additions')
    if {k for k in f if g[k]!=f[k]}!=amended:
        raise SystemExit('Unexpected changes to statement signatures')
    if Counter(a['anchors'])-Counter(b['anchors']):
        raise SystemExit('Missing anchors')
    print(f'v{n} to v{n+1}, retained with original type and number: {len(f)} of {len(f)}')
    print('Amended statements:',', '.join(k for k in g if k in amended))
    print('New statements:',', '.join(k for k in g if k in added))

def preserved(a,b):
    # An insertion renumbers proof environments. Compare multisets by kind.
    x,y=(r['proofs_and_equations'] for r in [a,b])
    for name in ('manual','additional','proof','equation','align'):
        def values(r):
            return Counter(v for k,v in r.items() if k.startswith(name+' '))
        A,B=values(x),values(y)
        lost=sum((A-B).values())
        if lost!=(3 if name=='proof' else 0):
            raise SystemExit('Unexpected change in '+name)
        if sum((B-A).values())!={'proof':4,'equation':2}.get(name,0):
            raise SystemExit('Unexpected insertion in '+name)
        print(name, 'retained signatures',sum((A&B).values()),'of',sum(A.values()))
    for k in ('integral_proof','five_proof','power_proof','intervention_proof','noise_proof','cone'):
        if x[k]!=y[k]:raise SystemExit('Appendix changed: '+k)

if __name__=='__main__':
    if len(sys.argv)>4:raise SystemExit('Usage: python3 compare.py [v6/paper [v5/paper [v4/paper]]]')
    regs={n:json.loads((root/f'v{n}-register.json').read_text()) for n in (4,5,6)}
    for n,path in zip([6,5,4],sys.argv[1:]):verify(collect(Path(path)),regs[n])
    current=collect(root/'paper')
    verify(json.loads((root/'volume-register.json').read_text()),current)
    r3=json.loads((root/'r3-register.json').read_text())
    previous=r3['statements']
    assert len(previous)==120 and all(current['statements'][k]==v for k,v in previous.items())
    assert current['statements'].keys()-previous.keys()=={'23.5'}
    assert current['statements']['23.5'][0]=='proposition'
    assert Counter(current['anchors'])==Counter(r3['anchors'])+Counter(['six:plate','prop:sixmodes'])
    old,new=[u['proofs_and_equations'] for u in (r3,current)]
    def serial(block,tag):
        return Counter(v for k,v in block.items() if k.startswith(tag+' '))
    for tag in ('manual','additional','equation','align'):
        assert serial(old,tag)==serial(new,tag)
    assert not (serial(old,'proof')-serial(new,'proof'))
    assert sum((serial(new,'proof')-serial(old,'proof')).values())==1
    assert {k for k in old if ' ' not in k and old[k]!=new[k]}=={'edits','editpairs'}
    print('All 120 R3 entries retained with 23.5 added. All prior proof and equation environments retained.')
    print('The two amended technical file signatures are edits and editpairs.')
    r2=json.loads((root/'r2-register.json').read_text())
    attested=r2['statements']
    published=r3['statements']
    added={'11.4':'proposition','11.5':'theorem','11.6':'corollary','11.7':'theorem','11.8':'theorem'}
    assert len(attested)==115 and all(published[k]==v for k,v in attested.items())
    assert {k:published[k][0] for k in published.keys()-attested.keys()}==added
    assert not (Counter(r2['anchors'])-Counter(current['anchors']))
    then,now=[D['proofs_and_equations'] for D in [r2,current]]
    for key in ['integral_proof','five_proof','power_proof','intervention_proof','noise_proof','cone']:
        assert then[key]==now[key]
    for prefix in ['proof','manual','additional','equation','align']:
        def group(d):return Counter(v for k,v in d.items() if k.startswith(prefix+' '))
        assert not (group(then)-group(now)),prefix
    refs=(root/'paper/refs.tex').read_text()
    assert signature(refs.split(r'\bibitem{BMVedit}')[0])==then['refs']
    print('R2 to R3: 115 prior numbered entries retained, 5 added in Section 11')
    print('Prior proof and equation signatures, appendices A-F and bibliography preserved')
    current=r2
    initial=json.loads((root/'prior-volume-register.json').read_text())
    for key in ('statements','proofs_and_equations'):
        if initial[key]!=current[key]:raise SystemExit('Changed Volume I signature in '+key)
    if Counter(initial['anchors'])-Counter(current['anchors']):raise SystemExit('Lost original Volume I anchor')
    print('Volume I first issue, all statement, proof, equation and bibliography signatures retained')
    for tag,before in [('textbook',json.loads((root/'textbook-register.json').read_text())),('v6',regs[6])]:
        if before['statements']!=current['statements']:raise SystemExit('Statement loss')
        x=before['proofs_and_equations']
        y=current['proofs_and_equations']
        for prefix in ('proof','manual','additional','equation','align'):
            def entries(D):return Counter(v for k,v in D.items() if k.startswith(prefix+' '))
            if entries(x)-entries(y):raise SystemExit('Proof or equation lost '+prefix)
        for k in ['integral_proof','five_proof','power_proof','intervention_proof','noise_proof','cone']:
            if x[k]!=y[k]:raise SystemExit(k+' changed')
        if tag=='v6' and Counter(before['anchors'])-Counter(current['anchors']):raise SystemExit('Missing research anchors')
        print(tag,'115 numbered entries, prior proof and equation signatures and appendices A-F retained')
    source=(root/'paper')
    M=[(s.stem,name,signature(body)) for s in sorted(source.glob('*.tex'))
       for body,name in re.findall(r'(\\begin\{bridge\}.*?\\label\{(m:\w+)\}.*?\\end\{bridge\})',s.read_text(),re.S)]
    assert [list(t) for t in M]==json.loads((root/'bridge-register.json').read_text()) and len(M)==7
    print('Seven additional statements M1-M7 agree with their register')
    transition(regs[4],regs[5],4,{'2.7','2.8','7.1','7.3','7.4','23.1'},
        {'3.8':'proposition','23.3':'theorem','23.4':'corollary','42.2':'corollary'})
    transition(regs[5],regs[6],5,{'14.4','25.3'},{'3.9':'theorem'})
    preserved(regs[5],regs[6])
