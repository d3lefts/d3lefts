#!/usr/bin/env python3
"""Replay atlas integrity/membership/uniqueness/coverage and export exact invariants.
Requires Python 3.10+ and networkx (tested method with 3.6.1).
"""
import argparse
import hashlib
import itertools as it
import json
from math import comb
from pathlib import Path
import networkx as nx

def require(ok, message):
    if not ok:
        raise ValueError(message)

def admissible(g, s, t):
    return max(map(len, nx.find_cliques(g)), default=0) < s and max(
        map(len, nx.find_cliques(nx.complement(g))), default=0) < t

def invariants(g):
    n = len(g)
    e = g.number_of_edges()
    deg = sorted(dict(g.degree()).values())
    triangles = sum(nx.triangles(g).values()) // 3
    independent_triples = sum(nx.triangles(nx.complement(g)).values()) // 3
    wedges = sum(comb(d, 2) for d in deg)
    require(wedges == triangles + independent_triples + (n-2)*e - comb(n,3),
            "triple-count identity failed")
    return dict(edges=e, degrees=deg, triangles=triangles,
                independent_triples=independent_triples, wedges=wedges)

def verify(doc):
    require(doc["schema"] == "nightfall-combinatorial-atlas-v1", "schema")
    atlas6 = [g for g in nx.graph_atlas_g() if len(g) == 6]
    require(len(atlas6) == 156, "reference atlas size")
    out = []
    seen = set()
    for d in doc["datasets"]:
        name, s, t, n = d["id"], d["s"], d["t"], d["n"]
        require(name == f"r{s}{t}_{n}" and name not in seen, "slice identity")
        seen.add(name)
        lines = d["graphs"]
        require(len(lines) == d["count"] and len(set(lines)) == len(lines), name+": count")
        raw = ("\n".join(lines)+"\n").encode("ascii")
        require(len(raw) == d["byte_count"], name+": bytes")
        require(hashlib.sha256(raw).hexdigest() == d["mirror_manifest_sha256"], name+": SHA256")
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                == d["mirror_git_blob"], name+": git blob")
        gs = [nx.from_graph6_bytes(line.encode("ascii")) for line in lines]
        require(all(len(g) == n and admissible(g,s,t) for g in gs), name+": membership")
        require(not any(nx.is_isomorphic(g,h) for g,h in it.combinations(gs,2)), name+": isomorphism duplicate")
        if n == 6:
            expected = [g for g in atlas6 if admissible(g,s,t)]
            require(len(expected)==len(gs) and all(any(nx.is_isomorphic(g,h) for h in gs)
                    for g in expected), name+": coverage")
        out.extend(dict(slice=name, graph6=line, **invariants(g)) for line,g in zip(lines,gs))
    require(len(out) == doc["record_count"], "total count")
    return out

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--input", type=Path, default=Path(__file__).with_name("ramsey_seed.json"))
    p.add_argument("--invariants", type=Path, help="optional output JSON")
    a = p.parse_args()
    rows = verify(json.loads(a.input.read_text()))
    if a.invariants:
        a.invariants.write_text(json.dumps(rows, indent=2)+"\n")
    print(f"PASS: {len(rows)} graphs; source hashes, membership, distinct isomorphism classes, order-six coverage, triple identity")
if __name__ == "__main__":
    main()
