#!/usr/bin/env python3
"""Verify the *source-level* interface manifest; does not build or check Lean.
Run: python3 audit.py /path/to/pinned/abc-lean [--index-out path]
Only Python stdlib. Input files must have the exact pinned Git blob hashes.
"""
import argparse, hashlib, json, re
from pathlib import Path

PIN = "6b1a33c1a32933e35fb9584b09ac00f74f4eea16"
BLOBS = {
    "Statements.lean": "37e5490fa1d03cb4e847a11989592d14be463f4f",
    "Check.lean": "a474332172e7d9569af90a8246e2896fb52a911a",
    "Challenge.lean": "b9672b0a6209bda6a3016c66d2a08a4f1c7f3d28",
    "comparator.json": "90dd53807d25668cdae8c1bdb80446c345defdd0",
    "lakefile.toml": "db347f73470a965adf96eab55ded27cd5f15825c",
    "lake-manifest.json": "b372bcf69cf304c1fd5ce44861b017f91729ce34",
    "lean-toolchain": "00f848359b1cdaf7c12cd6b7acc5b4364752e154",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(test, message):
    if not test:
        raise ValueError(message)

def audit(root):
    src = {}
    for name, expected in BLOBS.items():
        b = (root / name).read_bytes()
        got = hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
        require(got == expected, f"blob mismatch: {name}")
        src[name] = b.decode("utf-8")
    file = None
    manifest = []
    for lineno, line in enumerate(src["Statements.lean"].splitlines(), 1):
        m = re.fullmatch(r"/-! ### From `([^`]+)` -/", line)
        if m:
            file = m[1]
        m = re.match(r"def (\w+) : Prop :=", line)
        if m:
            require(file is not None, "missing source module")
            name = m[1]
            manifest.append({"name": name, "module": file, "statement_line": lineno,
                             "check_declaration": f"Statements.{name}.proof"})
    names = [x["name"] for x in manifest]
    require(len(names) == len(set(names)) == 287, "unexpected statement inventory")
    checks = re.findall(r"^theorem Statements\.(\w+)\.proof\s*:\s*Statements\.(\w+)\s*:=\s*@Theorems\.(\w+)",
                        src["Check.lean"], re.M)
    challenges = re.findall(r"^theorem Statements\.(\w+)\.proof\s*:\s*Statements\.(\w+)\s*:=\s*sorry\b",
                            src["Challenge.lean"], re.M)
    require(checks == [(n,n,n) for n in names], "type binding mismatch")
    require(challenges == [(n,n) for n in names], "challenge name/type mismatch")
    cmp = json.loads(src["comparator.json"])
    require(cmp["theorem_names"] == [f"Statements.{n}.proof" for n in names], "comparator list mismatch")
    require(set(cmp["permitted_axioms"]) == AXIOMS, "unexpected permitted axioms")
    require((cmp["challenge_module"],cmp["solution_module"]) == ("Challenge","Check"), "wrong comparator modules")
    guards = re.findall(r"^/-- info: '([^']+)' depends on axioms: \[([^\]]+)\] -/\n#guard_msgs[^\n]*\n#print axioms (.+)$",
                        src["Check.lean"], re.M)
    require(len(guards) == 292 and all(n == target and set(ax.split(", ")) == AXIOMS for n,ax,target in guards),
            "unexpected source axiom guards")
    require([n for n,_,_ in guards[:287]] == cmp["theorem_names"], "missing theorem axiom guards")
    require(src["lean-toolchain"].strip() == "leanprover/lean4:v4.36.0", "toolchain mismatch")
    mathlib = next(x for x in json.loads(src["lake-manifest.json"])["packages"] if x["name"]=="mathlib")
    require(mathlib["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Mathlib mismatch")
    require("Challenge" not in re.search(r"defaultTargets = \[(.*?)\]",src["lakefile.toml"])[1],
            "Challenge present in defaultTargets")
    require(all(not re.search(r"^import (?:.*\b)?Challenge\b",src[p],re.M) for p in ("Statements.lean","Check.lean")),
            "Challenge imported by audited statement/check files")
    return {"source_commit": PIN, "status":"SOURCE_INTERFACE_ONLY_NOT_LEAN_REPLAY",
            "pinned_blobs": BLOBS, "propositions":len(names),
            "sanity_propositions":sum(x["module"].endswith("/Sanity.lean") for x in manifest),
            "proof_type_bindings":len(checks),"challenge_entries":len(challenges),
            "comparator_targets":len(cmp["theorem_names"]),"axiom_guards":len(guards),
            "axiom_only_extras":len(guards)-len(names),"theorems":manifest}

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout",type=Path)
    ap.add_argument("--index-out",type=Path)
    args=ap.parse_args()
    result=audit(args.checkout)
    if args.index_out:
        args.index_out.write_text(json.dumps(result,indent=2)+"\n")
    print("PASS source interface audit:", {k:result[k] for k in ("status","propositions","sanity_propositions","proof_type_bindings","challenge_entries","comparator_targets","axiom_guards","axiom_only_extras")})
