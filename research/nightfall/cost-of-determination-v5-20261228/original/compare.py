"""Compare v5 with the v5 register and check continuity of numbered results.
An optional argument supplies the v4 paper directory to reconstruct the baseline.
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
    assert len(sections)==49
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

if __name__=='__main__':
    if len(sys.argv)>2: raise SystemExit("Usage: python3 compare.py [path-to-v4/paper]")
    v4=json.loads((root/'v4-register.json').read_text())
    v5=json.loads((root/'v5-register.json').read_text())
    if sys.argv[1:]:
        verify(collect(Path(sys.argv[1])),v4)
    verify(v5,collect(root/'paper'))
    a,b=v4['statements'],v5['statements']
    added={'3.8':'proposition','23.3':'theorem','23.4':'corollary','42.2':'corollary'}
    amendments={'2.7','2.8','7.1','7.3','7.4','23.1'}
    if not (a.keys()<=b.keys() and len(a)==110 and all(a[k][0]==b[k][0] for k in a)):
        raise SystemExit('Missing v4 identifier or a changed statement type')
    if {k:b[k][0] for k in b.keys()-a.keys()}!=added:
        raise SystemExit('Unexpected additions')
    if {k for k in a if b[k]!=a[k]}!=amendments:
        raise SystemExit('Unexpected changes to statement signatures')
    if Counter(v4['anchors'])-Counter(v5['anchors']):
        raise SystemExit('Missing v4 anchors')
    print('Present with original type and number:',len(a),'of',len(a),'v4 entries')
    print('Amended statements:',', '.join(k for k in b if k in amendments))
    print('New statements:',', '.join(k for k in b if k in added))
