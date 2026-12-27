#!/usr/bin/env python3
"""Second verifier: recursively partition full input sets; polynomial reduction.
No imports from search_pack.py or verify_pack.py. Uses actual squared values.
"""
import hashlib, itertools, json, pathlib, copy
P=pathlib.Path(__file__).with_name('pack_n9_d4.json')
raw=P.read_bytes(); obj=json.loads(raw)
# Enumerate coefficients as integers 0..8, with x = x%3 + (x//3)t.
def square(x):
    a,b=x%3,x//3
    return (a*a-b*b)%3+3*((2*a*b)%3)
# The branch convention is part of the witness format, not an inference from search code.
branch={0:'0',2:'1',1:'2',6:'3',3:'4'}
X=list(itertools.product([1,-1],repeat=9))
assert obj['n']==9 and obj['depth']==4

def check(tree):
    visits=[0]*5; leaves=set()
    def walk(node, ids, depth):
        assert ids and depth<=4
        if set(node)=={'leaf'}:
            assert len(ids)==1 and type(node['leaf']) is int and node['leaf']==ids[0]
            assert ids[0] not in leaves
            leaves.add(ids[0]); visits[4]+=1; return
        assert set(node)=={'a','children'} and depth<4
        a=node['a']; assert len(a)==10 and all(len(c)==2 and all(type(z) is int and 0<=z<3 for z in c) for c in a)
        buckets={}
        for i in ids:
            z=[sum(c[j]*v for c,v in zip(a,(1,)+X[i]))%3 for j in [0,1]]
            key=branch[square(z[0]+3*z[1])]
            buckets.setdefault(key,[]).append(i)
        assert set(buckets)==set(node['children'])
        visits[depth]+=1
        for key,b in buckets.items():walk(node['children'][key],b,depth+1)
    walk(tree,list(range(512)),0); assert leaves==set(range(512)); return visits
print('Recursive exact partition audit PASS:',check(obj['tree']))
for name,mutation in [('missing root branch',lambda t:t['children'].pop(next(iter(t['children'])))),('all-zero root row',lambda t:t.update(a=[[0,0]]*10))]:
    t=copy.deepcopy(obj['tree']);mutation(t)
    try:check(t)
    except AssertionError:print('Negative control rejected:',name)
    else:raise AssertionError('bad witness accepted')
t=copy.deepcopy(obj['tree']); node=t
while 'leaf' not in node:node=next(iter(node['children'].values()))
node['leaf']^=1
try:check(t)
except AssertionError:print('Negative control rejected: incorrect leaf')
else:raise AssertionError('bad witness accepted')
print('SHA256',hashlib.sha256(raw).hexdigest())
# GF(5) explicit construction: each branch's second result distinguishes its members.
def eval5(a,x):return (a[0]+sum(b*s for b,s in zip(a[1:],x)))**2%5
second={0:(0,1,0,1),1:(1,2,0,1),4:(0,1,2,3)}
seen={}
for x in itertools.product([1,-1],repeat=3):
    y=eval5((1,1,2,2),x); t=(y,eval5(second[y],x)); assert t not in seen;seen[t]=x
print('GF(5) three-sign packet PASS:', sorted(seen.items()))
