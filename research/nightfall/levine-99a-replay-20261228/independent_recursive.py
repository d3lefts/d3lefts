"""Directly check the combinatorial condition of Definition 4.4 for all
1062 recursive tables left after the supplied linear certificates."""
from pathlib import Path
from itertools import combinations
from collections import Counter
D=Path('bundle/src/rank4')
planes=sorted({tuple(sorted((0,a,b,a^b))) for a,b in combinations(range(1,16),2)})
assert len(planes)==35
def recognize(word):
    p={a:tuple(word[2*a-2:2*a]) for a in range(1,16)}
    assert all(a!=b for a,b in p.values())
    for U in planes:
        cosets=sorted({tuple(sorted(x^a for a in U)) for x in range(16)}-{U})
        ed=[];chars=[]
        for C in cosets:
            a=C[0];base=p[a]
            if any(set(p[x])!=set(base) for x in C):break
            ed.append(tuple(sorted(base)))
            chars.append(tuple(int(p[a^u]!=base) for u in U))
        if len(ed)!=3:continue
        if len(set(ed))!=3 or len(set(sum(ed,())))!=3:continue
        if len(set(chars))!=1:continue
        char=dict(zip(U,chars[0]))
        if any(char[a^b]!=(char[a]^char[b]) for a in U for b in U):continue
        return U
    return None
left=(D/'left').read_text().splitlines()
assert len(left)==len(set(left))==6104
linear=[x.split()[0] for x in (D/'lin').read_text().splitlines()]
assert len(linear)==len(set(linear))==5042 and set(linear)<=set(left)
rem=sorted(set(left)-set(linear));assert len(rem)==1062
cn=Counter()
for word in rem:
    plane=recognize(word)
    assert plane is not None,word
    cn[plane]+=1
print('recursive tables',len(rem),'distinct planes',len(cn),'PASS')
print(sorted(cn.items()))

# Compute the subgroup action independently from 4D basis maps preserving L.
# For one 15-pair word, restrict to actions that preserve its first seven
# pairs (up to renaming), then normalize the full 15-pair word.
from functools import lru_cache
import json
def canonical(s):
    rename={};out=[]
    for x in s:
        if x not in rename:rename[x]=chr(97+len(rename))
        out.append(rename[x])
    return ''.join(out)
def bit(a,r):return (a&r).bit_count()%2
@lru_cache(None)
def section_actions(anchor):
    out=[]
    for a in range(1,8):
      for b in range(1,8):
       if a==b:continue
       for c in range(1,8):
        if c in (a,b,a^b):continue
        image=[(a if z&1 else 0)^(b if z&2 else 0)^(c if z&4 else 0) for z in range(8)]
        for row in range(8):
         for phase in range(2):
          first=[]
          for z in range(1,8):
            q=image[z];f=bit(z,row)^phase
            first+=list(anchor[2*q-2:2*q][::(-1 if f else 1)])
          if canonical(first)==anchor:
           out.append((image,row,phase))
    return out
def canon_word(s):
    ans=s
    for image,row,phase in section_actions(s[:14]):
      for shift in range(8):
       for extra in (0,1):
        buf=[]
        for z in range(1,16):
          q=image[z&7]^(8^shift if z&8 else 0)
          f=bit(z&7,row)^phase^(extra if z&8 else 0)
          buf+=list(s[2*q-2:2*q][::(-1 if f else 1)])
        ans=min(ans,canonical(buf))
    return ans
opened=[l.split()[0] for l in (D/'lin').read_text().splitlines() if l.split()[1]=='open']
assert len(opened)==1876
orbits={canon_word(s) for s in opened};assert len(orbits)==147
targets={x[0] for name in ('single','allpot') for x in json.loads((D/(name+'.json')).read_text())}
assert len(targets)==147 and targets==orbits
print('open words',len(opened),'normalized orbits',len(orbits),'exact match to 109+38 witnesses PASS')
