import numpy as np, json, sys
from itertools import product
from pathlib import Path
seed=int(sys.argv[1]) if len(sys.argv)>1 else 20261124
n=9; depth=4; rng=np.random.default_rng(seed)
X=np.array([(1,)+s for s in product((1,2),repeat=n)],dtype=np.int16)
lookup=np.array([0,1,1,2,3,4,2,4,3],dtype=np.int8)
stat={'calls':[0]*5,'samples':[0]*5,'backtracks':[0]*5}; fail=set()
def search(ids,d):
    stat['calls'][d]+=1
    if len(ids)==1:return {'leaf':int(ids[0])}
    if d==0 or len(ids)>5**d:return None
    key=(d,tuple(map(int,ids)))
    if key in fail:return None
    sub=X[ids]; cap=5**(d-1)
    budget={1:2048,2:8192,3:16384,4:2048}[d]; bs=256
    for i in range(0,budget,bs):
        a=rng.integers(0,3,(2,n+1,bs),dtype=np.int16)
        labels=lookup[3*((sub@a[0])%3)+(sub@a[1])%3]
        counts=np.stack([(labels==j).sum(0) for j in range(5)])
        stat['samples'][d]+=bs
        choices=np.flatnonzero(counts.max(0)<=cap)
        choices=choices[np.argsort((counts[:,choices]**2).sum(0))]
        for j in choices:
            children={}; success=True
            for v in sorted(range(5),key=lambda v:-counts[v,j]):
                if counts[v,j]==0:continue
                child=search(ids[labels[:,j]==v],d-1)
                if child is None:success=False;break
                children[str(v)]=child
            if success:return {'a':a[:,:,j].T.tolist(),'children':children}
            stat['backtracks'][d]+=1
    fail.add(key); return None
result=search(np.arange(len(X)),depth)
print('seed',seed,'success',result is not None,'stats',stat,flush=True)
if result: Path(__file__).with_name('pack_n9_d4.json').write_text(json.dumps({'n':n,'depth':depth,'seed':seed,'tree':result,'statistics':stat},indent=2)+'\n')
