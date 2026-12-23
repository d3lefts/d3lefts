"""Source-dependency and exact statement checks, not a Lean kernel replay."""
from pathlib import PurePosixPath
import re,sys,zipfile,hashlib
from fractions import Fraction
with open(sys.argv[1],'rb') as f:
    if hashlib.file_digest(f,'sha256').hexdigest()!='fec7d4543c1722f4fb7de84ac1e3d660fc18c0915bb49e3a8a4ea45b3548de5b':raise ValueError('pinned ZIP SHA')
with zipfile.ZipFile(sys.argv[1]) as z:
    paths=set(z.namelist());seen=set()
    def rd(path):return z.read(path).decode('utf-8-sig')
    def closure(path):
        if path in seen:return
        seen.add(path)
        s=rd(path)
        if re.search(r'\b(?:native_decide|sorry|sorryAx|admit|axiom|unsafe|ofReduceBool|ofReduceNat)\b',s):
            raise ValueError('unexpected reduction token in '+path)
        for m in re.findall(r'^(?:(?:public|meta|private) )*import\s+([\w.]+)',s,re.M):
            p=m.replace('.','/')+'.lean'
            if p in paths:closure(p)
    closure('F3/Reduction.lean')
    if len(seen)!=207:raise ValueError(f'dependency closure {len(seen)}')
    s=rd('F3/Statement.lean'); t=rd('F3/Theorem.lean')
    for x in ('interior K','IsCompact K','sSup','sInf','u ≠ (0,0,0)','2 + Real.sqrt 2'):
        if x not in s:raise ValueError('statement changed: '+x)
    if 'reduction Geo4.accepted cv ne hl' not in t or 'value_of_cases Geo4.accepted' not in t:
        raise ValueError('entry does not use the accepted catalogue')
    print('Formal entry and 207-source F3.Reduction closure confirmed; no native-decide/proof-hole markers in project sources of this closure.')
u=Fraction(1970,577)-2
if not (0<u and u*u<2):raise ValueError('threshold')
print('The numerical 1970/577 cutoff lies below the sharp 2+sqrt(2) claim.')
