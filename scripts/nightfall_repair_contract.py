#!/usr/bin/env python3
"""Compare manuscript repair boundaries without claiming Lean certification."""
import argparse
import hashlib
import json
from pathlib import Path

from nightfall_e2e import strict_unit, validate_coverage


def canonical_bytes(data):
    return json.dumps(data, ensure_ascii=True, sort_keys=True,
                      separators=(",", ":")).encode("ascii")


def snapshot(contract, pin):
    obligations = validate_coverage(contract, contract)
    unit = strict_unit(contract)
    if unit is None:
        raise ValueError("repair contract requires a complete typed Main inventory")
    types = unit["statement_types"]
    return {
        "coverage_id": contract["coverage_id"],
        "manuscript": contract["manuscript"],
        "manuscript_sha256": contract["manuscript_sha256"],
        "review_reference": contract["review_reference"],
        "compiler_lock_sha256": hashlib.sha256(pin).hexdigest(),
        "directory": unit["directory"],
        "statement_module": unit["statement_module"],
        "statement_sha256": unit["statement_sha256"],
        "statement_sources": unit.get("statement_sources"),
        "claims": {
            o["id"]: {"location": o["location"],
                      "types": {n: types[n] for n in o["declarations"]}}
            for o in obligations
        },
    }


def verify_repair(before, after):
    """A proof repair may change implementations, never the signed boundary."""
    changed = sorted(k for k in before.keys() | after.keys()
                     if before.get(k) != after.get(k))
    if changed:
        raise ValueError("repair changed the reviewed boundary: " + ", ".join(changed))
    return hashlib.sha256(canonical_bytes(after)).hexdigest()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline", type=Path, help="reviewed typed inventory at immutable baseline")
    p.add_argument("candidate", type=Path)
    p.add_argument("--baseline-pin", type=Path, required=True)
    p.add_argument("--candidate-pin", type=Path, required=True)
    a = p.parse_args()
    digest = verify_repair(snapshot(json.loads(a.baseline.read_bytes()), a.baseline_pin.read_bytes()),
                           snapshot(json.loads(a.candidate.read_bytes()), a.candidate_pin.read_bytes()))
    print("PASS: reviewed manuscript repair boundary unchanged " + digest)
