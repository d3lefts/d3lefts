"""Independent sparse verification of direct proof-value expression paths.
Usage: python verify_edges.py RH-solution.ndjson edge-witnesses.json
"""
import json
import re
import sys
paths=[
 [752605,752597,697567,695428,685341,680059,679343,677796,677239,677199,677166,677107,676957,676830,676738],
 [752605,752597,697567,695428,685341,680059,679908,679847,679750,679699]
]
expected={(a,b) for p in paths for a,b in zip(p,p[1:])}
with open(sys.argv[2]) as f: cert=json.load(f)
assert len(cert)==len(expected)
assert {(e['source'],e['target']) for e in cert}==expected
sources={a for a,b in expected}
wanted={n for e in cert for n in e['expressions']}
expr={}; values={}; root_type=None
with open(sys.argv[1],'rb') as f:
    for line in f:
        if b'"ie":' in line:
            # The pinned exporter emits one integer expression ID per line.
            tail=line.split(b'"ie":',1)[1]
            n=int(re.split(rb'[,}]',tail,maxsplit=1)[0])
            if n in wanted or n==22719215:
                x=json.loads(line)
                assert x['ie']==n and n not in expr
                expr[n]=x
        elif line.startswith((b'{"thm":',b'{"def":',b'{"opaque":')):
            x=json.loads(line); d=next(iter(x.values())); n=d['name']
            if n in sources:
                assert n not in values
                values[n]=d['value']
                if n==752605: root_type=d['type']
assert root_type==22719215 and expr[root_type]['const']=={'name':749474,'us':[]}
def children(x):
    if 'app' in x: return [x['app']['fn'],x['app']['arg']]
    for k in ('lam','forallE'):
        if k in x: return [x[k]['type'],x[k]['body']]
    if 'letE' in x: return [x['letE'][k] for k in ('type','value','body')]
    if 'proj' in x: return [x['proj']['struct']]
    return []
for e in cert:
    p=e['expressions']
    assert p and p[0]==values[e['source']]
    for a,b in zip(p,p[1:]): assert b in children(expr[a]) and b<a
    assert expr[p[-1]]['const']['name']==e['target']
print(f'PASS: {len(cert)} exact proof-value edges, {sum(len(e["expressions"]) for e in cert)} expression records across witnesses; stock RH root type constant confirmed.')
