#!/usr/bin/env python3
"""Compare the new automaton with Du's (inputs/du-automaton.txt): which edge words and
allowed triples are inherited, added or removed. Usage: provenance.py DU.txt NEW.txt"""
import sys
def read(p):
    t = open(p).read().split(); q = 0; n = int(t[q]); q += 1; na = int(t[q]); q += 1; R = set()
    for _ in range(na): R.add(tuple(map(int, t[q:q+3]))); q += 3
    ne = int(t[q]); q += 1; E = {}
    for _ in range(ne):
        i, a, c = int(t[q]), int(t[q+1]), int(t[q+2]); q += 3; E[(i, a)] = set(map(int, t[q:q+c])); q += c
    return R, E
Rd, Ed = read(sys.argv[1]); Rn, En = read(sys.argv[2])
ret = add = rem = 0
print("edge  Du  new  added  removed")
for e in sorted(set(Ed) | set(En)):
    d, f = Ed.get(e, set()), En.get(e, set())
    ret += len(d & f); add += len(f - d); rem += len(d - f)
    if d != f: print(f"{e[0]}->{e[1]}  {len(d)}  {len(f)}  +{len(f-d)}  -{len(d-f)}")
print(f"words: Du {sum(map(len, Ed.values()))}, new {sum(map(len, En.values()))}; inherited {ret}, added {add}, removed {rem}")
print(f"non-empty edges: Du {sum(1 for v in Ed.values() if v)}, new {sum(1 for v in En.values() if v)}")
print(f"allowed ordered triples: Du {len(Rd)}, new {len(Rn)}; kept {len(Rd & Rn)}, dropped {len(Rd - Rn)}, new {len(Rn - Rd)}")
