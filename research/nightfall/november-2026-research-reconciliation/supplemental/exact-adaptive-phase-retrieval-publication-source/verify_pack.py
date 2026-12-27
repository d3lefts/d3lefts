#!/usr/bin/env python3
"""Independent, standard-library verifier: actual GF(9) squares, no numpy or generator imports."""
import json, hashlib, itertools, pathlib, sys
P=pathlib.Path(__file__).with_name('pack_n9_d4.json')
b=P.read_bytes(); witness=json.loads(b); assert witness['n']==9 and witness['depth']==4
root=witness['tree']
# F_9=F_3[t]/(t^2+1); explicit multiplication, not generator orbit lookup.
def add(x,y):return ((x[0]+y[0])%3,(x[1]+y[1])%3)
def mul(x,y):return ((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3)
def dot(a,x):
    y=(0,0)
    for c,v in zip(a,x):y=add(y,mul(c,v))
    return y
# Translate actual squared field elements to the witness's branch numbering.
labels={(0,0):'0',(2,0):'1',(1,0):'2',(0,2):'3',(0,1):'4'}
seen_leaves=set(); counts={}; nodes={}; partitions={}
def structural(node,depth):
    if 'leaf' in node:
        assert set(node)=={'leaf'} and 0<=node['leaf']<512 and depth<=4
        assert node['leaf'] not in seen_leaves; seen_leaves.add(node['leaf']);return
    assert depth<4 and set(node)=={'a','children'}
    assert len(node['a'])==10 and all(len(a)==2 and all(type(v)==int and 0<=v<3 for v in a) for a in node['a'])
    assert node['children'] and set(node['children'])<=set(labels.values())
    nodes[depth]=nodes.get(depth,0)+1
    for child in node['children'].values():structural(child,depth+1)
structural(root,0)
assert len(seen_leaves)==512
for idx,s in enumerate(itertools.product((1,2),repeat=9)):
    node=root; d=0; transcript=[]; x=[(1,0)]+[(v,0) for v in s]
    while 'leaf' not in node:
        y=dot(node['a'],x); sq=mul(y,y); key=labels[sq]
        transcript.append(key);node=node['children'][key];d+=1
    assert node['leaf']==idx and d<=4,(idx,s,node,d)
    counts[d]=counts.get(d,0)+1
    partitions[transcript[0]]=partitions.get(transcript[0],0)+1
assert sum(counts.values())==512
# Actual source-coordinate calibrated oracle in dimension k=10, including arbitrary zero masks.
# Each of the nine non-anchor coordinates is in {0,+,-}, giving 3**9 configurations.
# Choose fixed nonzero roots u_j (varied by position), anchor root u0;
# substitute known +1 for absent signs by moving its coefficient to anchor.
def inv(x):
    return next(y for y in itertools.product(range(3),repeat=2) if mul(x,y)==(1,0))
roots=[(1,1),(2,1),(0,1),(1,2),(2,0),(1,0),(0,2),(2,2),(1,1),(2,1)]
invs=list(map(inv,roots)); zero=(0,0)
checked=0
for states in itertools.product((0,1,2),repeat=9):
    # Global anchor sign -1, with every absent coordinate represented as +1.
    # x_j=-u_j*s_j, or zero; use actual squared linear queries.
    x=[mul((2,0),roots[0])]+[mul(((-v)%3,0),roots[j+1]) for j,v in enumerate(states)]
    signs=tuple(v or 1 for v in states); idx=sum((v==2)*2**(8-j) for j,v in enumerate(signs))
    node=root;d=0
    while 'leaf' not in node:
        a=node['a']; anchor=tuple(a[0]); coeff=[]
        for j,v in enumerate(states):
            if v==0: anchor=add(anchor,a[j+1]);coeff.append(zero)
            else:coeff.append(mul(a[j+1],invs[j+1]))
        row=[mul(anchor,invs[0])]+coeff
        y=dot(row,x);node=node['children'][labels[mul(y,y)]];d+=1
    assert node['leaf']==idx and d<=4
    checked+=1
print('PASS: all 512 sign vectors; depth histogram',counts,'root partition',partitions)
print('PASS: all',checked,'support/sign configurations with actual calibrated squared-linear oracle')
print('Internal nodes by depth',nodes,'total',sum(nodes.values()))
print('Witness SHA256',hashlib.sha256(b).hexdigest())
