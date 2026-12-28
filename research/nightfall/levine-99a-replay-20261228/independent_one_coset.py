"""Independent literal scoring of Boudali's supplied one-coset witnesses.
Does not verify completeness of the 15-pair enumeration: author full replay
and independent section orbit check are separate.
"""
import json
from fractions import Fraction
from pathlib import Path
from itertools import product
from functools import lru_cache
import numpy as np
D=Path('bundle/src/rank4')
def sign(a,r):return (-1)**((a&r).bit_count()%2)
@lru_cache(None)
def colors(m):return np.array(list(product((-1,1),repeat=m)),dtype=np.int64)
def data(word):
    assert len(word)==30
    names=list(dict.fromkeys(word))
    assert names==list('abcdefghijklmnopqrstuvwxyz'[:len(names)])
    pairs=[(names.index(word[i]),names.index(word[i+1])) for i in range(0,30,2)]
    assert all(a!=b for a,b in pairs)
    y=colors(len(names))
    # values per color, frequency, row
    V=np.stack([(y[:,i]-y[:,j])[:,None]*np.array([sign(a,r) for r in range(16)]) for a,(i,j) in enumerate(pairs,1)],axis=1)
    return y,V
def weighted_maxsum(word,weights):
    _,V=data(word)
    k=[sum(w for d,w in enumerate(weights,1) if (a&d).bit_count()%2) for a in range(1,16)]
    # NumPy object arithmetic avoids fixed-width overflow for huge witnesses.
    v=(V*np.array(k,dtype=object)[None,:,None]).sum(axis=1)
    return sum(v.max(axis=1)),len(v)
def eval_single(word,weights,terms):
    y,V=data(word)
    assert len(weights)==15 and weights[0]>0 and min(weights)>=0
    A=V[:,:7,:].sum(axis=1);J=V[:,7:,:].sum(axis=1)
    total=5*weights[0]*J-32*weights[0]
    for w,d in zip(weights[1:],(d for d in range(1,16) if d!=8)):
        B=V[:,[(d&a).bit_count()%2==1 for a in range(1,16)],:].sum(axis=1)
        total+=5*w*(B-J)
    for w,(phi,p,q,k) in terms:
        assert w>=0 and 1<=k<=3 and len(phi)==16 and len(p)==len(q)==(1<<k)-1
        assert all(0<=v<1<<k for v in phi)
        B=sum((y[:,i]-y[:,j])[:,None]*np.array([sign(a,r) for r in phi]) for a,(i,j) in enumerate(zip(p,q),1))
        total+=w*(5*(A-B)-4*(8-(1<<k)))
    assert int(total.max(axis=1).sum())<=0
    return len(y)
def main():
    seen=set();n=0;c=0
    for line in (D/'lin').read_text().splitlines():
        word,status,*ws=line.split()
        if status!='proved':continue
        w=list(map(int,ws))
        assert len(w)==15 and sum(w)>0 and all(v>=0 for d,v in enumerate(w,1) if d!=8)
        assert word not in seen;seen.add(word)
        mx,m=weighted_maxsum(word,w);assert 5*mx<=32*sum(w)*m
        c+=1;n+=m
    assert c==3166
    print('linear exclusions',c,'literal colorings',n,flush=True)
    singles=json.loads((D/'single.json').read_text());assert len(singles)==109
    n=sum(eval_single(*v) for v in singles)
    print('regrouping exclusions',len(singles),'literal colorings',n,flush=True)
    caps=[]
    for word,*_ in json.loads((D/'allpot.json').read_text()):
        _,V=data(word);total=V.sum(axis=1)
        caps.append(Fraction(int(total.max(axis=1).sum()),len(V)))
    assert len(caps)==38 and max(caps)==Fraction(25,2)
    print('remaining caps',len(caps),'largest',max(caps),'PASS',flush=True)
if __name__=='__main__':main()
