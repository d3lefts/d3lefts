#!/usr/bin/env python3
"""Emit C49a/Data.lean (Du's format) for an automaton text file plus its rate certificate.
Usage: python3 -I gen_lean.py automaton.txt cert.json > Data.lean"""
import sys, json

def read(path):
    tok = open(path).read().split(); p = 0
    n = int(tok[p]); p += 1; na = int(tok[p]); p += 1
    allowed = []
    for _ in range(na):
        allowed.append(tuple(map(int, tok[p:p+3]))); p += 3
    ne = int(tok[p]); p += 1
    E = {}
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p+1]), int(tok[p+2]); p += 3
        E[(i, a)] = sorted(int(x) for x in tok[p:p+c]); p += c
    return n, allowed, E

def trie(words, d=0):
    if not words: return ".empty"
    if d == 15: return ".leaf"
    lo = [w for w in words if not (w >> d) & 1]
    hi = [w for w in words if (w >> d) & 1]
    return f"(.node {trie(lo, d+1)} {trie(hi, d+1)})"

def main():
    n, allowed, E = read(sys.argv[1]); C = json.load(open(sys.argv[2]))
    assert n == 10 and C["n"] == 10
    mask = 0
    for (i, j, k) in allowed: mask |= 1 << ((i*10+j)*10+k)
    edges = sorted(e for e in E if E[e])
    o = []
    o.append("module\n\npublic import C49a.Trie15\n\n@[expose] public section\n\nnamespace C49aSunflower.Data\n\nopen C49aSunflower.Trie15\n\nabbrev State := Fin 10\n")
    o.append(f"def allowedMask : ℕ := {mask}\n")
    o.append("def allowedB (i j k : State) : Bool := allowedMask.testBit ((i.val * 10 + j.val) * 10 + k.val)\n")
    o.append("def allowed (i j k : State) : Prop := allowedB i j k = true\n")
    o.append("instance (i j k : State) : Decidable (allowed i j k) := by unfold allowed; infer_instance\n")
    for (i, a) in edges:
        o.append(f"def e_{i}_{a} : BitTrie := {trie(E[(i,a)])}\n")
    o.append("def edge (i j : State) : BitTrie :=\n  match i.val, j.val with\n" + "".join(f"  | {i}, {a} => e_{i}_{a}\n" for (i, a) in edges) + "  | _, _ => .empty\n")
    o.append("def M (i j : State) : ℕ :=\n  match i.val, j.val with\n" + "".join(f"  | {i}, {a} => {len(E[(i,a)])}\n" for (i, a) in edges) + "  | _, _ => 0\n")
    o.append("def finish (i : State) : ℕ := if i.val < 2 then 1 else 0\n")
    o.append("def subEig (i : State) : ℕ :=\n  match i.val with\n" + "".join(f"  | {i} => {v}\n" for i, v in enumerate(C["subEig"])) + "  | _ => 0\n")
    for k in ["P_num", "Q_den", "K0_init", "D_init", "bound_num", "bound_den"]:
        o.append(f"def {k} : ℕ := {C[k]}\n")
    o.append("end C49aSunflower.Data\n")
    sys.stdout.write("\n".join(o))

main()
