#!/usr/bin/env python3
"""Endpoint-first planning. A focused unit is not a manuscript certificate."""
import argparse
import hashlib
import json
import os
from pathlib import Path

from nightfall_e2e import validate, validate_coverage, strict_unit
from nightfall_repair_contract import canonical_bytes, snapshot

def focused_unit(contract, ids):
    obligations = validate_coverage(contract, contract)
    full = strict_unit(contract)
    if full is None:
        raise ValueError("freeze and review the exact proposition inventory before typed planning")
    if not ids:
        return full
    by_id = {o["id"]: o for o in obligations}
    if len(set(ids)) != len(ids) or not set(ids) <= set(by_id):
        raise ValueError("unknown or duplicate obligation ID")
    names = sorted({n for i in ids for n in by_id[i]["declarations"]})
    mapping = contract.get("endpoint_modules", {})
    if not isinstance(mapping, dict) or any(n not in mapping for n in names):
        raise ValueError("provide an explicit endpoint-to-module map for the selected obligations")
    if not all(isinstance(mapping[n], str) and mapping[n] for n in names):
        raise ValueError("invalid endpoint-to-module entry")
    # The statement module is a separate frozen source root. Main stays the
    # only whole-manuscript replay; focused roots never count as that replay.
    modules = sorted({full["statement_module"], *(mapping[n] for n in names)})
    if "Main" in modules:
        raise ValueError("map to the smallest source modules, not aggregate Main")
    tag = hashlib.sha256(json.dumps(sorted(ids)).encode()).hexdigest()[:16]
    unit = dict(full, id="focus-" + tag, modules=modules, declarations=names,
                statement_types={n: full["statement_types"][n] for n in names})
    validate({"schema": "nightfall-e2e/v1", "manuscript": contract["manuscript"], "units": [unit]})
    return unit

def backlog(doc):
    """Order explicit open obligations, without treating reported status as a receipt."""
    if doc.get("schema") != "nightfall-endpoint-intake/v1":
        raise ValueError("wrong intake schema")
    rows = doc["obligations"]
    by_id = {r["id"]: r for r in rows}
    if len(by_id) != len(rows):
        raise ValueError("duplicate obligation")
    for r in rows:
        if r["state"] not in ("open", "reported-match"):
            raise ValueError("unknown intake state")
        if not set(r["depends_on"]) <= set(by_id):
            raise ValueError("unknown dependency")
    memo = {}
    def descendants(i, trail=()):
        if i in trail:
            raise ValueError("cycle in intake dependency graph")
        if i not in memo:
            direct = {r["id"] for r in rows if i in r["depends_on"]}
            memo[i] = direct.union(*(descendants(j, trail + (i,)) for j in direct))
        return memo[i]
    for i in by_id:
        descendants(i)
    todo = {i for i,r in by_id.items() if r["state"] == "open"}
    ready = [r for r in rows if r["id"] in todo and not (set(r["depends_on"]) & todo)]
    ready.sort(key=lambda r: (-len(memo[r["id"]] & todo), r["id"]))
    return {"manuscript": doc["manuscript"], "source": doc["source"],
            "denominator": len(rows), "reported_matches": len(rows)-len(todo),
            "outstanding": sorted(todo), "ready": [
                dict(r, downstream_open=sorted(memo[r["id"]] & todo)) for r in ready],
            "certification_status": "intake only; require typed endpoints and actual receipts"}

def inside(root, name):
    p = (root / name).resolve()
    if Path(name).is_absolute() or not p.is_relative_to(root):
        raise ValueError("use a repository-relative path")
    return p

def select_with_context(root, requested_unit="", requested_inventory="", requested_ids="", requested_mode=""):
    root = root.resolve()
    selector = json.loads((root / ".nightfall/certify.json").read_text())
    if requested_unit and (requested_inventory or requested_ids):
        raise ValueError("select a replay unit OR an inventory, not both")
    if requested_unit:
        selector = {"unit": requested_unit}
    elif requested_inventory:
        selector = {"inventory": requested_inventory,
                    "obligations": requested_ids.split(",") if requested_ids else []}
    elif requested_ids:
        raise ValueError("obligations require an inventory")
    mode = requested_mode or selector.get("mode", "receipt")
    if mode not in ("receipt", "diagnostics"):
        raise ValueError("mode must be receipt or diagnostics")
    if ("unit" in selector) == ("inventory" in selector):
        raise ValueError("selector must name exactly one unit or inventory")
    if "inventory" in selector:
        selected = inside(root, selector["inventory"])
        raw = selected.read_bytes()
        contract = json.loads(raw)
        ids = selector.get("obligations", [])
        if not isinstance(ids, list) or not all(isinstance(i,str) and i for i in ids):
            raise ValueError("obligations must be a list of nonempty IDs")
        unit = focused_unit(contract, ids)
        scope = "focused" if ids else "full typed inventory"
        context = {"manuscript_boundary": snapshot(
            contract, (root / "docs/lean-compiler-lock.json").read_bytes()),
            "obligations": sorted(ids or [o["id"] for o in contract["obligations"]])}
    else:
        selected = inside(root, selector["unit"])
        raw = selected.read_bytes()
        unit = json.loads(raw)
        scope = "named endpoints"
        context = {}
    context.update(scope=scope, manifest_path=selected.relative_to(root).as_posix(),
                   manifest_sha256=hashlib.sha256(raw).hexdigest())
    validate({"schema":"nightfall-e2e/v1", "manuscript":"source replay", "units":[unit]})
    if "modules" not in unit or len(set(unit["declarations"])) != len(unit["declarations"]):
        raise ValueError("require source-only unit with unique endpoints")
    project = inside(root, unit["directory"] + "/project")
    if not project.is_dir():
        raise ValueError("missing project")
    return unit, mode, scope, context


def select(root, requested_unit="", requested_inventory="", requested_ids="", requested_mode=""):
    return select_with_context(root, requested_unit, requested_inventory, requested_ids, requested_mode)[:3]


def workflow_selection(outfile):
    unit, mode, scope, context = select_with_context(
        Path.cwd(), *(os.environ.get(k, "") for k in
          ("REQUESTED_UNIT", "REQUESTED_INVENTORY", "REQUESTED_IDS", "REQUESTED_MODE")))
    payload = canonical_bytes({"unit": unit, "mode": mode, "context": context})
    outfile.write_bytes(payload)
    digest = hashlib.sha256(payload).hexdigest()
    expected = os.environ.get("EXPECTED_SELECTION_SHA256", "")
    if expected and expected != digest:
        raise ValueError("receipt selection differs from diagnostic selection")
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        print("selection_sha256=" + digest, file=f)
        print("mode=" + mode, file=f)
        print("scope=" + scope, file=f)
    print("Selected " + scope + "; mode=" + mode)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--inventory", type=Path)
    p.add_argument("--ids", nargs="*", default=[])
    p.add_argument("--backlog", type=Path)
    p.add_argument("--workflow-selection", type=Path)
    a = p.parse_args()
    if sum(bool(v) for v in (a.inventory, a.backlog, a.workflow_selection)) != 1:
        p.error("provide exactly one input mode")
    if a.workflow_selection:
        workflow_selection(a.workflow_selection)
        raise SystemExit(0)
    doc = json.loads((a.inventory or a.backlog).read_text())
    print(json.dumps(focused_unit(doc, a.ids) if a.inventory else backlog(doc), indent=2))
