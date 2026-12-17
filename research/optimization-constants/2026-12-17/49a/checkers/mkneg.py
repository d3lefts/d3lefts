#!/usr/bin/env python3
"""Make tampered copies of an automaton for negative controls. Usage: mkneg.py IN OUTDIR"""
import sys, os
def read(path):
    tok = open(path).read().split(); p = 0
    n = int(tok[p]); p += 1; na = int(tok[p]); p += 1
    R = []
    for _ in range(na): R.append(tuple(map(int, tok[p:p+3]))); p += 3
    ne = int(tok[p]); p += 1; E = {}
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p+1]), int(tok[p+2]); p += 3
        E[(i, a)] = [int(x) for x in tok[p:p+c]]; p += c
    return n, R, E
def write(path, n, R, E):
    with open(path, "w") as f:
        f.write(f"{n}\n{len(R)}\n" + "".join(f"{i} {j} {k}\n" for i, j, k in R))
        es = [e for e in sorted(E) if E[e]]
        f.write(f"{len(es)}\n" + "".join(f"{i} {a} {len(E[(i,a)])} " + " ".join(map(str, E[(i,a)])) + "\n" for i, a in es))
n, R, E = read(sys.argv[1]); out = sys.argv[2]
# T1: add the forbidden last-bit triple (0,1,1) and its permutations
R1 = R + [t for t in [(0,1,1),(1,0,1),(1,1,0)] if t not in R]
write(os.path.join(out, "T1_bad_lastbit.txt"), n, R1, E)
# T2: drop the triple (0,0,4) and its permutations (a destination reached from (0,0,0))
bad = {(0,0,4),(0,4,0),(4,0,0)}
write(os.path.join(out, "T2_drop_triple.txt"), n, [t for t in R if t not in bad], E)
# T3: add one word to edge 0->3 that is not already there (smallest unused 15-bit word)
E3 = {k: list(v) for k, v in E.items()}
w = next(x for x in range(1 << 15) if x not in set(E3[(0,3)]))
E3[(0,3)].append(w)
write(os.path.join(out, "T3_extra_word.txt"), n, R, E3)
# T4: duplicate one word on edge 0->0 (inflates the count)
E4 = {k: list(v) for k, v in E.items()}; E4[(0,0)].append(E4[(0,0)][0])
write(os.path.join(out, "T4_duplicate_word.txt"), n, R, E4)
# T5: move one word of 0->1 onto 0->0 if absent there (same word count, different family)
E5 = {k: list(v) for k, v in E.items()}
w5 = next(x for x in E5[(0,1)] if x not in set(E5[(0,0)]))
E5[(0,1)].remove(w5); E5[(0,0)].append(w5)
write(os.path.join(out, "T5_moved_word.txt"), n, R, E5)
print("made 5 tampered copies; T3 word", w, "T5 word", w5)
