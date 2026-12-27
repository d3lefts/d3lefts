"""Verify inventory and axiom reports. Run lean/check.sh for live kernel compilation."""
from pathlib import Path
import sys,re
root=Path(__file__).resolve().parents[1]
logdir=Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs'
allowed={'Classical.choice','propext','Quot.sound'}
for file,ns,log,n in [('SpatialWave','SpatialWave','spatialwave',5),('Unification','Unified','unification',7),('LocalContinuity','LocalContinuity','localcontinuity',8),('Continuum','Continuum','continuum',6),('ClockPairs','ClockPairs','clockpairs',3),('ConditionalRealism','ConditionalRealism','legacy',72)]:
    code=(root/'lean'/(file+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',code):
        sys.exit('Review gap or forbidden declaration in '+file)
    names=[ns+'.'+x for x in re.findall(r'^(?:theorem|lemma)\s+(\w+)',code,re.M)]
    marked=[x if '.' in x else ns+'.'+x for x in re.findall(r'^#print axioms\s+([\w.]+)',code,re.M)]
    output=(logdir/(log+'.log')).read_text()
    if re.search(r'error[:(]|uses .sorry.',output):
        sys.exit('Lean error in '+file)
    got=[]
    for m in re.finditer(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",output):
        deps={v.strip() for v in (m[2] or '').split(',') if v.strip()}
        if deps-allowed: sys.exit('Unexpected dependencies: '+str(deps-allowed))
        got.append(m[1])
    if not (len(names)==len(set(names))==n and sorted(names)==sorted(marked)==sorted(got)):
        sys.exit(f'FAIL {file} inventory defined {len(names)}, marked {len(marked)}, reported {len(got)}')
    print('PASS',file,n,'named Lean declarations, standard axioms only')

