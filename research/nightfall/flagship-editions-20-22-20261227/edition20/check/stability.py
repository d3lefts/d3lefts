"""Check the rational stability margins. Run after the two exact price replays."""
import json
from pathlib import Path
from fractions import Fraction as Q
base=Path(__file__).resolve().parent
first=json.loads((base.parent/'inputs/NIGHTFALL_Future_Observation_Audit/cert.json').read_text())['upper']
more=json.loads((base/'thresholds.json').read_text())['upper']
def check(c):
    if not c:raise ValueError("stability constant")
def slope(c):
    s=sum(abs(g) for m,u,v,g in c['terms'] if (m,u,v)!=(0,0,0))
    return Q(2*s,18*c['scale'])
check(len(first)==4 and len(more)==100)
for label,rows,expected,gap,window in [
    ('three reports',first,Q(7,4),Q(122444,267097),Q(134432,16827111)),
    ('all budgets',first+more,Q(47,24),Q(3246348288,72*101430080),Q(9152,223463145))]:
    slope_max=max(map(slope,rows))
    check(max(1,slope_max)==expected)
    check(Q(4,9)<gap<Q(8,17))
    check((gap-Q(4,9))/slope_max==window)
    print('PASS',label,len(rows),'slope',slope_max,'gap over 4/9',gap-Q(4,9),'open epsilon bound',window)

