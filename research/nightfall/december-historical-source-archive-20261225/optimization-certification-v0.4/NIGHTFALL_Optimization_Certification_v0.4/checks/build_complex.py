"""Construct and export a triangulated presentation with an edge labelling.
Run with --write to regenerate or without flags to compare with the artifacts.
"""
from pathlib import Path
import json, sys
from itertools import combinations

out=Path(__file__).resolve().parents[1]/"certificates"
identity=(1,2,3,4,5)

def multiply(a,b):
    return tuple(a[i-1] for i in b)

def inv(a):
    return tuple(a.index(i)+1 for i in identity)

def build():
    labels={}
    def setlabel(i,j,a):
        assert i!=j
        if j<i:
            i,j,a=j,i,inv(a)
        assert labels.setdefault((i,j),a)==a
    def get(i,j):
        return labels[i,j] if i<j else inv(labels[j,i])
    # 1 = base, 1231 = x, 1451 = y. Each first edge carries the generator.
    for loop,sigma in [([1,2,3,1],(2,1,4,3,5)),([1,4,5,1],(3,2,5,4,1))]:
        for j,(a,b) in enumerate(zip(loop,loop[1:])):
            setlabel(a,b,sigma if j==0 else identity)
    words=['xxYYY','x'+'yX'*4+'y']
    loops={'x':[1,2,3],'X':[1,3,2],'y':[1,4,5],'Y':[1,5,4]}
    k=6
    triangles=[]
    records=[]
    for word in words:
        path=sum((loops[c] for c in word),[])
        m=len(path)
        W=list(range(k,k+m))
        z=k+m
        k=z+1
        pref=identity
        for i in range(m):
            j=(i+1)%m
            a,b,c,d=path[i],path[j],W[i],W[j]
            step=get(a,b)
            triangles.extend([sorted((a,b,d)),sorted((a,c,d)),sorted((z,c,d))])
            setlabel(a,c,identity)
            setlabel(a,d,step)
            setlabel(c,d,step)
            setlabel(z,c,pref)
            pref=multiply(pref,step)
        assert pref==identity
        records.append(dict(word=word,outer=path,inner=W,center=z))
    assert set(labels)=={e for f in triangles for e in combinations(f,2)}
    return dict(vertices=k-1,disks=records,facets=sorted(triangles),
                directed_labels=[[a,b,list(labels[a,b])] for a,b in sorted(labels)])
if __name__=="__main__":
    assert __debug__
    data=build()
    files={'complex52.json':json.dumps(data,separators=(',',':'))+'\n',
           'triangles52.txt':''.join(' '.join(map(str,t))+'\n' for t in data['facets'])}
    for n,s in files.items():
        if sys.argv[1:]==['--write']:
            (out/n).write_text(s)
        assert (out/n).read_text()==s
    print('PASS reproducible complex with',data['vertices'],'vertices and',len(data['facets']),'triangles')
