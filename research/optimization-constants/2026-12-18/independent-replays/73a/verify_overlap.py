"""No imports from Liu's verifier; cross-audit immutable inputs."""
import csv, hashlib, json, pathlib, re, subprocess, sys, zipfile
L='fec7d4543c1722f4fb7de84ac1e3d660fc18c0915bb49e3a8a4ea45b3548de5b'
P='767986a1831dd5393deafbaef43b4f9f07c08fe99cd3c081407e36479a5ff643'
def check(cond,msg):
    if not cond: raise ValueError(msg)
def zipfile_checked(name,sha):
    with open(name,'rb') as f: check(hashlib.file_digest(f,'sha256').hexdigest()==sha,'archive hash '+name)
    return zipfile.ZipFile(name)
formal=zipfile_checked(sys.argv[1],L)
paper=zipfile_checked(sys.argv[2],P)
def rd(z,f):return z.read(f).decode('utf-8-sig')
def trips(s):return [tuple(map(int,m)) for m in re.findall(r'\((-?\d+),\s*(-?\d+),\s*(-?\d+)\)',s)]
forms={k:trips(v) for k,v in re.findall(r'^def marks_(\w+)\s*:[^\n]*?\s*:=\s*(\[[^\]]+\])',rd(formal,'Flatness/Catalogue.lean')+'\n'+rd(formal,'tools/Later.lean'),re.M)}
cases=list(csv.reader(rd(formal,'work/Geo4/Formal62_cases.csv').splitlines()))[1:]
p_cases=list(csv.DictReader(rd(paper,'supplement/cases.csv').splitlines()))
p_marks=json.loads(rd(paper,'supplement/marks.json'))
check(len(cases)==62 and len(p_cases)==52,'sizes')
check(len({r[0] for r in cases})==62 and len({r['data_key'] for r in p_cases})==52,'distinctness')
for name,k,var,prop,ok,trust,n,pts in cases:
    check(set(forms[name])==set(map(tuple,json.loads(pts))) and len(forms[name])==int(k), 'Lean declaration vs audit CSV: '+name)
    if int(k)>4:
        check(set(forms[name])==set(map(tuple,p_marks[name])),'paper-facet coordinates: '+name)
pset={x['data_key'] for x in p_cases}
check(pset=={r[0] for r in cases if int(r[1])>4},'paper catalogue precisely all non-tetrahedral rows')
check(sum(int(r[6])>0 for r in cases)==25,'native rows')
check(sum(int(r[6])>0 and int(r[1])>4 for r in cases)==20,'native rows covered by paper cases')
print('Literal-coordinate match: all 52 paper cases. Native: 20 overlapping rows + 5 tetrahedral rows.')
for suffix in ['T11','SQ','Bi11','Bi12']:
    src=rd(formal,'Geo4/Extra'+suffix+'.lean')
    inp={m:trips(v) for m,v in re.findall(r'^def (tris|dirs|extra) .+? := (\[[^\]]+\])',src,re.M)}
    name,i,j=re.search(r'theorem exactList : scan marks_(\w+) tris dirs (-?\d+) (-?\d+) = extra := by native_decide',src).groups()
    a=forms[name]; tris=inp['tris']; dirs=inp['dirs']
    check(len(tris)%4==0 and all(v in a for ix,v in enumerate(tris) if ix%4!=3),'triangle shape')
    check(all(abs(q)<=100 for v in a+tris+dirs for q in v) and max(abs(int(i)),abs(int(j)))<=1,'integer safety envelope')
    data=' '.join(map(str,[len(a),len(tris)//4,len(dirs),int(i),int(j)]+[q for v in a+tris+dirs for q in v]))
    out=subprocess.run([sys.argv[3]],input=data,text=True,capture_output=True,check=True).stdout
    seen=[tuple(map(int,l.split())) for l in out.splitlines()]
    check(inp['extra']==seen,'native scan mismatched '+suffix)
    print(f'{suffix}: independently recomputed 970299-point scan; {len(seen)} survivors in exact Lean order')
