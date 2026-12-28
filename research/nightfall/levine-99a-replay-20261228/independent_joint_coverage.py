"""Reconstruct coverage of the raw joint table space by the tested list.
The tested keys are input evidence (joint_replay/work/seen.txt); all group
actions and partial identifications independently reconstructed."""
from functools import lru_cache
from itertools import product,combinations,permutations
from pathlib import Path
import json
D=Path('bundle/src/rank4')
def can(s):
    z=''.join(dict.fromkeys(s))
    return s.translate(str.maketrans(z,'abcdefghijklmnopqrstuvwxyz'[:len(z)]))
def bit(x,r):return (x&r).bit_count()%2
@lru_cache(None)
def action(a,b,c,row,phase,shift,flip):
    image=[(a if z&1 else 0)^(b if z&2 else 0)^(c if z&4 else 0) for z in range(8)]
    out=[]
    for z in range(1,16):
        q=image[z&7]^(8^shift if z&8 else 0)
        f=bit(z&7,row)^phase^(flip if z&8 else 0)
        out.extend([2*(q-1)+f,2*(q-1)+(f^1)])
    return tuple(out)
def apply(s,p):return ''.join(s[i] for i in p)
@lru_cache(None)
def allowed(anchor):
    out=[]
    for a in range(1,8):
      for b in range(1,8):
       if a==b:continue
       for c in range(1,8):
        if c in (a,b,a^b):continue
        for phase in range(2):
         for row in range(8):
          g=(a,b,c,row,phase)
          p=action(*g,0,0)
          if can(apply(anchor,p[:14]))==anchor:out.append(g)
    return out
@lru_cache(None)
def best_for(s,g):
    # Choose the least outside representative after fixing the section action.
    return min((can(apply(s,action(*g,h,f))),h,f) for h,f in product(range(8),range(2)))
def normalize(s):
    rep,g,h,f=min((v,g,h,f) for g in allowed(s[:14]) for v,h,f in (best_for(s,g),))
    return rep,g,h,f
@lru_cache(None)
def identifications(k,a,b):
    # Explicitly choose the matched subset of right-hand endpoints and
    # inject it into the left-hand new endpoints; unmatched remain fresh.
    out=[]
    for n in range(min(a-k,b-k)+1):
      for chosen in combinations(range(k,b),n):
       for targets in permutations(range(k,a),n):
        m=dict(zip(chosen,targets));fresh=a
        for j in range(k,b):
            if j not in m:m[j]=fresh;fresh+=1
        out.append(str.maketrans({chr(97+x):chr(97+y) for x,y in m.items()}))
    return out
def main():
    pots=[s for s,*_ in json.loads((D/'allpot.json').read_text())]
    raw=[l.split()[0] for l in (D/'lin').read_text().splitlines() if l.split()[1]=='open']
    index={s:i for i,s in enumerate(pots)}
    live={}
    for s in raw:
        rep,g,h,f=normalize(s)
        if rep in index:live[s]=(rep,g,h,f)
    assert len(live)==245
    cover={tuple(l.split()) for l in Path('joint_replay/work/seen.txt').read_text().splitlines()};assert len(cover)==18975
    observed=set();pairs=0;count=0;missing=[]
    for A,B in product(live,repeat=2):
        if A[:14]!=B[:14]:continue
        pairs+=1
        swap=index[live[A][0]]>index[live[B][0]]
        X,Y=(B,A) if swap else (A,B)
        s,g,h,f=live[X];t=live[Y][0];_,j,k=best_for(Y,g)
        p=action(*g,h,f);q=action(*g,j,k)
        names=len(set(A[:14]));a=len(set(A));b=len(set(B))
        for tr in identifications(names,a,b):
            v=B.translate(tr)
            x,y=(v,A) if swap else (A,v)
            glued=can(apply(x,p)+apply(y,q))
            assert glued[:30]==s
            key=s,t,glued[30:]
            count+=1
            if key not in cover:
                missing.append(key)
                if len(missing)>10:raise AssertionError(missing)
            observed.add(key)
    assert pairs==16073 and count==1081049
    assert not missing,missing
    assert observed==cover,(len(observed),len(cover))
    print('245 raw surviving tables; ordered compatible pairs',pairs,'raw partial identifications',count)
    print('distinct tested keys',len(observed),'missing',len(missing),'PASS')
if __name__=='__main__':main()
