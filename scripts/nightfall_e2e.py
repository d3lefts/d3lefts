#!/usr/bin/env python3
"""Receipt-first orchestration of independent, self-contained Lean replay units."""
import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import time
import urllib.request
from pathlib import Path

PLAN = ".nightfall/e2e.json"
WORKFLOW = ".github/workflows/nightfall-e2e-orchestrator.yml"
SCRIPT = "scripts/nightfall_e2e.py"
ID = re.compile(r"[a-z0-9][a-z0-9-]{0,63}\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
COVERAGE_ROOT = ".nightfall/coverage"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def path(value):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", value):
        raise ValueError(f"invalid repository path: {value!r}")
    if any(p in (".", "..") for p in value.split("/")):
        raise ValueError(f"unsafe repository path: {value}")
    return value


def statement_identity(unit):
    """Digest the reviewed proposition map, not only endpoint names."""
    fields = {k: unit[k] for k in ("statement_module", "statement_sha256", "statement_types")}
    if "statement_sources" in unit:
        fields["statement_sources"] = unit["statement_sources"]
    return hashlib.sha256(json.dumps(fields, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def strict_unit(contract):
    return next((u for u in contract.get("replay_units", []) if "statement_types" in u), None)


def validate(doc):
    if doc.get("schema") != "nightfall-e2e/v1" or not isinstance(doc.get("manuscript"), str) or not doc["manuscript"].strip():
        raise ValueError("manifest must identify manuscript and schema")
    units = doc.get("units", [])
    if not isinstance(units, list) or not 0 <= len(units) <= 64:
        raise ValueError("require 0–64 independent replay units")
    # New plain-source manuscripts use a single coherent import environment.
    # Legacy run.sh units remain readable for historical receipt recovery.
    if sum("modules" in u for u in units) > 1:
        raise ValueError("use one source-only manuscript unit: one project, one import graph, all endpoints")
    ids = set()
    for u in units:
        if not isinstance(u["id"], str) or not ID.fullmatch(u["id"]) or u["id"] in ids:
            raise ValueError("invalid or duplicate unit id")
        ids.add(u["id"])
        if not path(u["directory"]).startswith("research/nightfall/"):
            raise ValueError("unit must be in research/nightfall")
        if not isinstance(u.get("inputs", []), list):
            raise ValueError("inputs must be a list")
        for p in u.get("inputs", []):
            path(p)
        if not isinstance(u.get("declarations"), list) or not u["declarations"] or not all(isinstance(d, str) and d.strip() for d in u["declarations"]):
            raise ValueError("name the checked endpoints for every unit")
        if "modules" in u:
            modules = u["modules"]
            if not isinstance(modules, list) or not modules or len(set(modules)) != len(modules) or not all(
                isinstance(m, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", m) for m in modules
            ):
                raise ValueError("modules must be distinct Lean module names in dependency order")
            if u.get("receipt_only"):
                raise ValueError("source-only modules cannot be receipt-only")
            if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", n) for n in u["declarations"]):
                raise ValueError("source-only runner requires plain declaration names")
        statement_keys = {"statement_module", "statement_sha256", "statement_types"}
        if "statement_sources" in u and not statement_keys <= u.keys():
            raise ValueError("model source lock requires a frozen typed statement")
        if statement_keys & u.keys():
            if not statement_keys <= u.keys() or "modules" not in u:
                raise ValueError("incomplete frozen statement specification")
            if not SHA256.fullmatch(u["statement_sha256"]):
                raise ValueError("exact frozen statement source SHA-256 required")
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", u["statement_module"]):
                raise ValueError("invalid statement module")
            types = u["statement_types"]
            if not isinstance(types, dict) or set(types) != set(u["declarations"]) or not all(
                isinstance(n, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", n)
                for n in types.values()
            ):
                raise ValueError("every endpoint requires its frozen proposition name")
            if "statement_sources" in u:
                sources = u["statement_sources"]
                if not isinstance(sources, dict) or not sources or (
                    sources.get(u["statement_module"]) != u["statement_sha256"]
                ) or not all(isinstance(m, str) and re.fullmatch(
                    r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", m)
                    and isinstance(d, str) and SHA256.fullmatch(d)
                    for m, d in sources.items()
                ):
                    raise ValueError("invalid frozen statement source closure lock")
        if u.get("receipt_only") and not u.get("legacy"):
            raise ValueError("receipt-only unit requires legacy references")
        for old in u.get("legacy", []):
            for p in old.get("input_paths", []):
                path(p)
            if type(old["run"]) is not int or old["run"] <= 0:
                raise ValueError("legacy run must be a positive integer")
            if not path(old["workflow"]).startswith(".github/workflows/"):
                raise ValueError("legacy workflow path required")
            if not all(isinstance(old[k], str) and old[k] for k in ("job", "step")):
                raise ValueError("legacy exact job and proof step required")
    return units


def validate_coverage(contract, doc):
    """The baseline is a separate, reviewed manuscript inventory, not the replay plan."""
    if contract.get("schema") != "nightfall-manuscript-coverage/v1":
        raise ValueError("invalid manuscript coverage schema")
    for key in ("coverage_id", "manuscript", "manuscript_sha256"):
        if contract.get(key) != doc.get(key):
            raise ValueError("coverage identity mismatch: " + key)
    if not SHA256.fullmatch(contract.get("manuscript_sha256", "")):
        raise ValueError("exact manuscript SHA-256 required")
    if not isinstance(contract.get("review_reference"), str) or not contract["review_reference"].strip():
        raise ValueError("manuscript-to-declaration review reference required")
    obligations = contract.get("obligations")
    if not isinstance(obligations, list) or not obligations:
        raise ValueError("empty manuscript coverage inventory")
    seen = set()
    for ob in obligations:
        if not isinstance(ob.get("id"), str) or not ID.fullmatch(ob["id"]) or ob["id"] in seen:
            raise ValueError("invalid or duplicate manuscript obligation")
        seen.add(ob["id"])
        if not isinstance(ob.get("location"), str) or not ob["location"].strip():
            raise ValueError("manuscript section or claim locator required")
        ds = ob.get("declarations")
        if not isinstance(ds, list) or not ds or len(set(ds)) != len(ds) or not all(
            isinstance(d, str) and d.strip() for d in ds
        ):
            raise ValueError("every manuscript obligation needs explicit named endpoints")
    if "replay_units" in contract:
        units = validate({"schema": "nightfall-e2e/v1", "manuscript": doc["manuscript"], "units": contract["replay_units"]})
        if any("modules" in u for u in units):
            if len(units) != 1 or "statement_types" not in units[0] or units[0]["modules"] != ["Main"]:
                raise ValueError("full manuscript requires one Main replay with frozen statement types")
            if units[0]["statement_module"] == "Main":
                raise ValueError("freeze statements separately from editable proofs")
            expected = {n for ob in obligations for n in ob["declarations"]}
            if set(units[0]["declarations"]) != expected:
                raise ValueError("single Main replay must contain every manuscript endpoint")
            if units[0].get("legacy"):
                raise ValueError("typed Main replay cannot substitute legacy partial proof units")
    return obligations


def recover_branch_receipts(baseline, branch):
    """Append evidence only; the registered manuscript specification stays immutable."""
    if not isinstance(branch, dict):
        return list(baseline.get("archived_receipts", []))
    receipts = list(baseline.get("archived_receipts", []))
    # The branch cannot change obligations, the model/pin, or the proposition map.
    if ({k: v for k, v in baseline.items() if k != "archived_receipts"} !=
        {k: v for k, v in branch.items() if k != "archived_receipts"}):
        return receipts
    candidates = branch.get("archived_receipts", [])
    if not isinstance(candidates, list):
        return receipts
    for ref in candidates:
        if isinstance(ref, dict) and ref not in receipts:
            receipts.append(ref)
    # Every appended reference still passes verify_archive against original jobs.
    return receipts


def load_coverage(api, doc):
    cid = doc.get("coverage_id")
    if not isinstance(cid, str) or not ID.fullmatch(cid) or not SHA256.fullmatch(doc.get("manuscript_sha256", "")):
        return {"error": "Missing independent full-manuscript inventory ID or manuscript SHA-256."}
    # Only the repository's main-branch inventory is authoritative. A replay branch
    # cannot turn its own subset manifest into the coverage baseline.
    from urllib.error import HTTPError
    try:
        main = api.get("/branches/main")["commit"]["sha"]
        if not SHA.fullmatch(main):
            raise ValueError("invalid baseline commit")
        location = f"{COVERAGE_ROOT}/{cid}.json"
        f = api.get(f"/contents/{location}?ref={main}")
        raw = base64.b64decode(f["content"])
        contract = json.loads(raw)
        obligations = validate_coverage(contract, doc)
        receipts = list(contract.get("archived_receipts", []))
        receipt_source_commit = None
        # A branch can discover new receipts without a separate administrative
        # merge. Read only committed bytes; retain the authoritative main inventory.
        if Path(location).is_file():
            try:
                head = git("rev-parse", "HEAD")
                local = json.loads(git("show", f"{head}:{location}"))
                recovered = recover_branch_receipts(contract, local)
                if recovered != receipts:
                    receipts = recovered
                    receipt_source_commit = head
            except (ValueError, TypeError, OSError, subprocess.SubprocessError):
                pass
        return {"baseline_commit": main, "path": location,
                "receipt_source_commit": receipt_source_commit,
                "baseline_sha256": hashlib.sha256(raw).hexdigest(),
                "manuscript_sha256": contract["manuscript_sha256"],
                "review_reference": contract["review_reference"], "obligations": obligations,
                "replay_units": contract.get("replay_units", []),
                "archived_receipts": receipts,
                "lean_source_commit": contract.get("lean_source_commit"),
                "legacy_archive_only": strict_unit(contract) is None }
    except HTTPError as exc:
        if exc.code != 404:
            raise
        # A newly supplied manuscript carries its full inventory in its immutable
        # source branch until integrated. No separate administrative PR is required.
        try:
            location = f"{COVERAGE_ROOT}/{cid}.json"
            raw = Path(location).read_bytes()
            contract = json.loads(raw)
            obligations = validate_coverage(contract, doc)
            return {"baseline_commit": git("rev-parse", "HEAD"), "path": location,
                    "baseline_sha256": hashlib.sha256(raw).hexdigest(),
                    "manuscript_sha256": contract["manuscript_sha256"],
                    "review_reference": contract["review_reference"], "obligations": obligations,
                    "replay_units": contract.get("replay_units", []),
                    "archived_receipts": contract.get("archived_receipts", []),
                    "lean_source_commit": contract.get("lean_source_commit"),
                    "legacy_archive_only": strict_unit(contract) is None}
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as err:
            return {"error": "No valid manuscript inventory for " + cid + ": " + str(err)}
    except (ValueError, KeyError, TypeError) as exc:
        return {"error": "Invalid full-manuscript inventory: " + str(exc)}


def verify_archive(api, contract):
    """Reconcile the immutable proof sources for this manuscript, not today's checkout.

    An archive reference is eligible only through the manuscript's coverage inventory.
    A success in a partially failed run is usable; a failed proof job is not.
    """
    from concurrent.futures import ThreadPoolExecutor
    refs = contract.get("archived_receipts", [])
    expected = {d for ob in contract["obligations"] for d in ob["declarations"]}
    pin = contract.get("lean_source_commit", "")
    if refs and not SHA.fullmatch(pin):
        raise ValueError("archived receipts require original Lean source commit")
    def verify(ref):
        try:
            if not SHA.fullmatch(ref.get("source_commit", "")) or not ref["declarations"] or not set(ref["declarations"]) <= expected:
                raise ValueError("invalid archived source or declaration")
            run = api.get(f"/actions/runs/{ref['run']}")
            if ((run.get("head_repository") or {}).get("full_name") != api.repo
                or run.get("head_sha") != ref["source_commit"]
                or run.get("path", "").split("@")[0] != ref["workflow"]
                or run.get("event") not in ("pull_request", "push", "workflow_dispatch")
                or run.get("status") != "completed"):
                raise ValueError("original run provenance mismatch")
            # Exact original job, not a similarly named job or a later rerun.
            j = next((x for x in api.jobs(ref["run"]) if x["id"] == ref["job"]), None)
            if not j or not accepted_job([j], ref["name"], ref["step"]):
                raise ValueError("original proof job or proof step did not pass")
            log = api.logs(j["id"])
            clean = [re.sub(r"^\d{4}-\d\d-\d\dT\S+\s+", "", re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", x)).strip() for x in log.splitlines()]
            if any(line.startswith("Proof search: ") for line in clean):
                raise ValueError("generated proof must be committed before exact-source certification")
            typed = strict_unit(contract)
            if typed is not None and (set(ref["declarations"]) != expected or
                "PASS: frozen statement audit " + statement_identity(typed) not in clean or
                "PASS: source-only kernel replay and named axiom audit" not in clean):
                raise ValueError("no single full typed manuscript replay")
            # Receipt validity depends on original proof evidence and the reviewed
            # inventory, not the date the receipt was issued. Typed inventories
            # still require their exact frozen-statement audit above.
            if ref["source_commit"] not in clean:
                raise ValueError("original checkout SHA absent from log")
            if not any(re.search(r"Lean \(version [^,]+, [^,]+, commit "+re.escape(pin)+r", Release\)", x) for x in clean):
                raise ValueError("original Lean pin absent from log")
            names = [d for d in ref["declarations"] if named_evidence(log, d)]
            if len(names) != len(ref["declarations"]) and ref.get("comparator_directory"):
                if archived_comparator_evidence(api, dict(ref, lean_source_commit=pin), log):
                    names = list(ref["declarations"])
            if len(names) != len(ref["declarations"]):
                raise ValueError("missing allowed-axiom endpoint: "+", ".join(sorted(set(ref["declarations"])-set(names))))
            return {"id": "archive-"+str(j["id"]), "declarations": names, "run": run["id"],
                    "job": j["id"], "attempt": j.get("run_attempt"), "url": j["html_url"],
                    "source_commit": ref["source_commit"], "workflow": ref["workflow"],
                    "lean_source_commit": pin, "reused": True, "archived": True}, None
        except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
            return None, {"job":ref.get("job"), "run":ref.get("run"), "error":str(exc)}
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(verify, refs))
    return [a for a,b in results if a], [b for a,b in results if b]


def audit_inventory(api, file):
    raw = Path(file).read_bytes()
    contract = json.loads(raw)
    validate_coverage(contract, contract)
    records, errors = verify_archive(api, dict(contract, legacy_archive_only=strict_unit(contract) is None))
    verified = {d for r in records for d in r["declarations"]}
    missing = [{"id":ob["id"],"location":ob["location"],
                "declarations":sorted(set(ob["declarations"])-verified)}
               for ob in contract["obligations"] if set(ob["declarations"])-verified]
    return {"schema":"nightfall-manuscript-receipt-audit/v1","manuscript":contract["manuscript"],
            "manuscript_sha256":contract["manuscript_sha256"],
            "inventory_sha256":hashlib.sha256(raw).hexdigest(),
            "status":"manuscript-e2e-certified" if not missing else "incomplete",
            "checked_units":records,"missing":missing,"receipt_errors":errors,
            "new_compilations":0,"verified_declarations":sorted(verified)}


def clean_log(log):
    return [re.sub(r"^\d{4}-\d\d-\d\dT\S+\s+", "", re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", x)).strip() for x in log.splitlines()]


def named_evidence(log, declaration):
    # Lean's direct and Lake's info-prefixed/wrapped #print axioms output.
    # Never match an echo, partial list, warning, or unrelated diagnostic.
    lines = clean_log(log)
    name = re.escape(declaration)
    for i, raw in enumerate(lines):
        line = re.sub(r"^info: [^\s:]+\.lean:\d+:\d+: ", "", raw)
        if line == f"'{declaration}' does not depend on any axioms":
            return True
        prefix = f"'{declaration}' depends on axioms: ["
        if not line.startswith(prefix):
            continue
        for extra in lines[i+1:i+8]:
            if line.endswith("]"):
                break
            if not re.fullmatch(r"[A-Za-z0-9_.' ,]+\]?", extra):
                break
            line += " " + extra
        m = re.fullmatch(r"'" + name + r"' depends on axioms: \[([^\]]*)\]", line)
        if m and set(x.strip() for x in m.group(1).split(",") if x.strip()) <= ALLOWED_AXIOMS:
            return True
    return False


COMPARATOR_KERNELS = ("Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default")


def comparator_evidence(log, config, runner, declarations):
    # Comparator enforces the exact Challenge/Solution type match and axiom whitelist.
    # Bind the original committed config and actual six-kernel run; no green-job-only fallback.
    if config.get("challenge_module") != "Challenge" or config.get("solution_module") != "Solution":
        return False
    names = config.get("theorem_names")
    axioms = config.get("permitted_axioms")
    if not isinstance(names, list) or not names or not all(isinstance(x, str) for x in names):
        return False
    if not isinstance(axioms, list) or not all(isinstance(x, str) for x in axioms):
        return False
    if not set(declarations) <= set(names) or not set(axioms) <= ALLOWED_AXIOMS:
        return False
    if not all(fragment in runner for fragment in (
        "set -euo pipefail", 'cp -a "$src/project" "$work/project"',
        'cd "$work/project"', "lake comparator --paranoid", 'grep -F "Your solution is okay!"')):
        return False
    lines = clean_log(log)
    if not all(f"{k} kernel accepts the solution" in lines for k in COMPARATOR_KERNELS):
        return False
    if "Your solution is okay!" not in lines:
        return False
    exports = {}
    for line in lines:
        m = re.fullmatch(r"Exporting #\[(.*)\] from (Challenge|Solution)", line)
        if m:
            values = set(x.strip() for x in m.group(1).split(","))
            if "sorryAx" in values:
                return False
            exports.setdefault(m.group(2), []).append(values)
    return all(any(set(names) <= values for values in exports.get(module, []))
               for module in ("Challenge", "Solution"))


def archived_comparator_evidence(api, ref, log):
    directory = path(ref["comparator_directory"])
    if not directory.startswith("research/nightfall/"):
        return False
    def original_file(name):
        result = api.get(f"/contents/{directory}/{name}?ref={ref['source_commit']}")
        return base64.b64decode(result["content"]).decode("utf-8")
    config = json.loads(original_file("project/comparator.json"))
    runner = original_file("run.sh")
    lock = json.loads(original_file("release-lock.json"))
    if lock.get("lean_source_commit") != ref.get("lean_source_commit"):
        return False
    return comparator_evidence(log, config, runner, ref["declarations"])


def verified_names(api, record, log):
    """Direct axiom output or original exact six-kernel comparator challenge."""
    direct = {d for d in record["declarations"] if named_evidence(log, d)}
    if direct == set(record["declarations"]):
        return direct
    directory, commit = record.get("directory"), record.get("source_commit")
    if not directory or not commit or not SHA.fullmatch(commit):
        return direct
    lines = clean_log(log)
    if commit not in lines:
        return direct
    try:
        directory = path(directory)
        if not directory.startswith("research/nightfall/"):
            return direct
        def original(name):
            f = api.get(f"/contents/{directory}/{name}?ref={commit}")
            return base64.b64decode(f["content"]).decode()
        lock = json.loads(original("release-lock.json"))
        pin = lock["lean_source_commit"]
        if not SHA.fullmatch(pin) or not any(re.search(r"Lean \(version [^,]+, [^,]+, commit "+re.escape(pin)+r", Release\)", x) for x in lines):
            return direct
        config = json.loads(original("project/comparator.json"))
        runner = original("run.sh")
        if comparator_evidence(log, config, runner, record["declarations"]):
            return set(record["declarations"])
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError):
        pass
    return direct


def job_named(job, name):
    return job.get("name") in (name, "certification / " + name)


def coverage_result(api, coverage, records):
    if coverage.get("error") or not coverage.get("obligations"):
        return {"complete": False, "error": coverage.get("error", "No authoritative manuscript inventory."),
                "missing": [], "verified_declarations": []}
    expected = {d for ob in coverage["obligations"] for d in ob["declarations"]}
    verified = set()
    logs = {}
    errors = []
    for r in records:
        names = expected.intersection(r["declarations"]) - verified
        if not names:
            continue
        if r.get("archived") or r.get("verified_declarations"):
            verified.update(names if r.get("archived") else names.intersection(r["verified_declarations"]))
            continue
        try:
            if r["job"] not in logs:
                logs[r["job"]] = api.logs(r["job"])
            verified.update(names & verified_names(api, r, logs[r["job"]]))
        except (subprocess.SubprocessError, OSError) as exc:
            errors.append(f"Job {r['job']}: named evidence unavailable ({type(exc).__name__}).")
    missing = [{"id": ob["id"], "location": ob["location"],
                "declarations": sorted(set(ob["declarations"]) - verified)}
               for ob in coverage["obligations"] if set(ob["declarations"]) - verified]
    return {"complete": not missing, "baseline_commit": coverage["baseline_commit"],
            "baseline_sha256": coverage["baseline_sha256"], "path": coverage["path"],
            "manuscript_sha256": coverage["manuscript_sha256"], "review_reference": coverage["review_reference"],
            "receipt_source_commit": coverage.get("receipt_source_commit"),
            "missing": missing, "verified_declarations": sorted(verified), "evidence_errors": errors}


def spec(u):
    v = {k: u[k] for k in ("id", "directory", "declarations")} | {"inputs": sorted(u.get("inputs", []))}
    if "modules" in u:
        v["modules"] = u["modules"]
    for key in ("statement_module", "statement_sha256", "statement_types"):
        if key in u:
            v[key] = u[key]
    return v


def inputs(u, workflow):
    extra = ["docs/lean-compiler-lock.json", "lean-toolchain", ".github/actions/setup-nightfall-lean/action.yml",
             "scripts/nightfall_source_replay.py", "research/nightfall/formalization"] if "modules" in u else []
    return sorted(set([u["directory"], *u.get("inputs", []), workflow, *extra] + ([SCRIPT] if workflow == WORKFLOW else [])))


def fingerprint(commit, paths):
    if not SHA.fullmatch(commit):
        raise ValueError("expected immutable commit SHA")
    return {p: git("rev-parse", "--verify", f"{commit}:{path(p)}") for p in paths}


def same_inputs(old, new, paths):
    try:
        return fingerprint(old, paths) == fingerprint(new, paths)
    except subprocess.CalledProcessError:
        return False


def accepted_job(jobs, name, step):
    for j in jobs:
        if job_named(j, name) and j["conclusion"] == "success" and any(
            s["name"] == step and s["conclusion"] == "success" for s in j.get("steps", [])
        ):
            return j
    return None


def retry_transient(operation, transient, attempts=4):
    """Recover transient transport failures without converting missing evidence to success."""
    for attempt in range(attempts):
        try:
            return operation()
        except (OSError, subprocess.SubprocessError) as exc:
            if attempt + 1 == attempts or not transient(exc):
                raise
            time.sleep(2 ** attempt)


def transient_http(exc):
    from urllib.error import HTTPError, URLError
    if isinstance(exc, HTTPError):
        return exc.code in (408, 429, 500, 502, 503, 504)
    return isinstance(exc, (URLError, TimeoutError))


def transient_cli(exc):
    if isinstance(exc, subprocess.TimeoutExpired):
        return True
    return isinstance(exc, subprocess.CalledProcessError) and bool(
        re.search(r"HTTP (?:408|429|500|502|503|504)\b", str(exc.stderr or "")))


class API:
    def __init__(self):
        self.repo = os.environ["GITHUB_REPOSITORY"]
        self.token = os.environ["GH_TOKEN"]

    def get(self, suffix):
        req = urllib.request.Request("https://api.github.com/repos/" + self.repo + suffix,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28"})
        def request():
            with urllib.request.urlopen(req, timeout=45) as response:
                return json.load(response)
        return retry_transient(request, transient_http)

    def logs(self, job):
        return retry_transient(lambda: subprocess.check_output(
            ["gh", "api", "--allow-escape-sequences", f"/repos/{self.repo}/actions/jobs/{job}/logs"],
            text=True, timeout=90, stderr=subprocess.PIPE), transient_cli)

    def jobs(self, run):
        jobs = []
        for page in range(1, 11):
            batch = self.get(f"/actions/runs/{run}/jobs?filter=all&per_page=100&page={page}")["jobs"]
            jobs += batch
            if len(batch) < 100:
                return jobs
        raise RuntimeError("job pagination limit exceeded; refusing to guess")


def trusted(run, repo, workflow):
    return (run.get("head_repository") or {}).get("full_name") == repo and run.get("event") in (
        "push", "workflow_dispatch") and run.get("path", "").split("@")[0] == workflow and bool(
        SHA.fullmatch(run.get("head_sha", "")))


def legacy_pr_verified(api, run, job, unit, workflow):
    if run.get("event") != "pull_request" or (run.get("head_repository") or {}).get("full_name") != api.repo:
        return False
    if run.get("path", "").split("@")[0] != workflow or not SHA.fullmatch(run.get("head_sha", "")):
        return False
    body = git("show", f"{run['head_sha']}:{workflow}")
    if "github.event.pull_request.head.sha" not in body:
        return False
    log = api.logs(job["id"])
    lines = [re.sub(r"^\S+\s+", "", line).strip() for line in log.splitlines()]
    if run["head_sha"] not in lines:
        return False
    return set(unit["declarations"]) <= verified_names(api, dict(unit, source_commit=run["head_sha"]), log)


def receipt(run, job, unit, current, paths, reused):
    return {"id": unit["id"], "declarations": unit["declarations"], "run": run["id"],
            "job": job["id"], "attempt": job.get("run_attempt"), "url": job["html_url"], "source_commit": run["head_sha"],
            "directory": unit["directory"], "input_objects": fingerprint(current, paths), "reused": reused}


def recorded_plan_unit(api, jobs, old_commit, unit):
    """Recover the actual effective plan, including units added by the inventory."""
    j = next((j for j in jobs if job_named(j, "plan") and j.get("conclusion") == "success"), None)
    if not j:
        return False
    try:
        log = api.logs(j["id"])
    except (subprocess.SubprocessError, OSError):
        return False
    lines = [re.sub(r"^\d{4}-\d\d-\d\dT\S+\s+", "",
                    re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", line)) for line in log.splitlines()]
    for i, line in enumerate(lines):
        if line.strip() != "{" or i + 1 == len(lines) or not lines[i+1].lstrip().startswith('"manuscript":'):
            continue
        try:
            state, _ = json.JSONDecoder().raw_decode("\n".join(lines[i:]).lstrip())
            if state.get("commit") == old_commit and any(spec(v) == spec(unit) for v in state.get("pending", [])):
                return True
        except (ValueError, KeyError, TypeError):
            continue
    return False


def expand_units(doc, coverage):
    units = list(validate(doc))
    known = {u["id"]: u for u in units}
    for canonical in coverage.get("replay_units", []):
        old = known.get(canonical["id"])
        if old:
            if spec(old) != spec(canonical) or bool(old.get("receipt_only")) != bool(canonical.get("receipt_only")):
                raise ValueError("replay plan cannot redefine inventory unit " + canonical["id"])
            # A branch may add newly found legacy references, but cannot discard
            # the reviewed baseline's original references.
            merged = list(canonical.get("legacy", []))
            for legacy in old.get("legacy", []):
                if legacy not in merged:
                    merged.append(legacy)
            old = dict(old, legacy=merged)
            units = [old if u["id"] == old["id"] else u for u in units]
        else:
            units.append(canonical)
    return validate(dict(doc, units=units))


def job_evidence(api, run, job, unit):
    """Require actual original endpoint evidence even when Git objects match."""
    try:
        log = api.logs(job["id"])
        if run["head_sha"] not in clean_log(log):
            return False
        if "modules" in unit:
            lock = json.loads(git("show", f"{run['head_sha']}:docs/lean-compiler-lock.json"))
            pin = lock["lean_source_commit"]
            if not any(re.search(r"Lean \(version [^,]+, [^,]+, commit "+re.escape(pin)+r", Release\)", line)
                       for line in clean_log(log)):
                return False
            if any(line.startswith("Proof search: ") for line in clean_log(log)):
                return False  # generated source is not the checked-in source
            if "PASS: source-only kernel replay and named axiom audit" not in clean_log(log):
                return False
            if "statement_types" in unit and "PASS: frozen statement audit " + statement_identity(unit) not in clean_log(log):
                return False
        return set(unit["declarations"]) <= verified_names(
            api, dict(unit, source_commit=run["head_sha"]), log)
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError):
        return False


def workflow_history(api, this):
    """Search all accessible pages, not just the newest 100 jobs or this session."""
    from urllib.parse import urlencode
    seen = set()
    for filters in ({"branch": this["head_branch"]}, {}):
        for page in range(1, 11):
            query = urlencode(dict(filters, per_page=100, page=page))
            batch = api.get(f"/actions/workflows/{this['workflow_id']}/runs?{query}")["workflow_runs"]
            for run in batch:
                if run["id"] not in seen:
                    seen.add(run["id"])
                    yield run
            if len(batch) < 100:
                break
        else:
            # GitHub caps filtered searches at 1000. Older receipts belong in the
            # explicit reviewed archive; never silently declare history exhaustive.
            if filters:
                raise RuntimeError("branch history exceeds API limit; recover original archived references")


def required_names(coverage):
    return {d for ob in coverage.get("obligations", []) for d in ob["declarations"]}


def missing_mapping(coverage, names):
    return [{"id": ob["id"], "location": ob["location"],
             "declarations": sorted(set(ob["declarations"])-names),
             "conclusion": "unmapped-manuscript-obligation", "url": None}
            for ob in coverage.get("obligations", []) if set(ob["declarations"])-names]


def plan(api, doc, current, current_run):
    coverage = load_coverage(api, doc)
    this = api.get(f"/actions/runs/{current_run}")
    if not trusted(this, api.repo, WORKFLOW) or this["head_sha"] != current:
        raise RuntimeError("controller must run on exact same-repository push/dispatch commit")
    pending, reused, blocked = [], [], []
    def state():
        return {"manuscript": doc["manuscript"], "commit": current, "pending": pending,
                "reused": reused, "blocked": blocked, "coverage": coverage,
                "archive_errors": archive_errors, "receipt_first": True}
    archive_errors = []
    # E2E is a manuscript operation, never a request to invent a subset of proofs.
    # Ordinary research/component compilation remains independent of this entry point.
    if coverage.get("error") or not required_names(coverage):
        blocked.append({"id": "manuscript-inventory", "conclusion": "missing-reviewed-inventory",
                        "declarations": [], "url": None})
        return state()
    expected = required_names(coverage)
    # A completely certified manuscript must exit with zero new compilations,
    # even when its old sources or the replay manifest are absent today.
    if coverage.get("archived_receipts"):
        reused, archive_errors = verify_archive(api, coverage)
    archived_names = {d for r in reused for d in r["declarations"]}
    if expected <= archived_names:
        return state()
    if coverage.get("legacy_archive_only"):
        blocked.append({"id": "main-replay", "conclusion": "migrate-incomplete-legacy-manuscript-to-one-typed-Main",
                        "declarations": sorted(expected - archived_names), "url": None})
        return state()
    typed = strict_unit(coverage)
    if typed is not None:
        # Never combine partial receipts or independent environments for a new manuscript.
        # A verified full typed archive already returned above.
        reused.clear()
        archived_names.clear()
        all_units = expand_units(doc, coverage)
        if len(all_units) != 1 or spec(all_units[0]) != spec(typed):
            raise ValueError("one canonical Main replay only")
    units = [u for u in expand_units(doc, coverage)
             if set(u["declarations"]) & (expected-archived_names)]
    mapped = archived_names | {d for u in units for d in u["declarations"]}
    gaps = missing_mapping(coverage, mapped)
    # A missing mapping is a closure blocker, not a reason to discard other work.
    blocked.extend(gaps)
    history = list(workflow_history(api, this)) if units else []
    job_cache = {}
    for u in units:
        recovered = {d for r in reused for d in r["declarations"]}
        if not set(u["declarations"]) & (expected-recovered):
            continue
        paths = inputs(u, WORKFLOW)
        if not u.get("receipt_only"):
            try:
                fingerprint(current, paths)
            except subprocess.CalledProcessError:
                blocked.append(dict(spec(u), conclusion="missing-source", url=None))
                continue
            if "modules" in u:
                missing = [m for m in u["modules"] if not
                    (Path(u["directory"]) / "project" / (m.replace(".", "/") + ".lean")).is_file()]
                if missing:
                    blocked.append(dict(spec(u), conclusion="missing-module", missing_modules=missing, url=None))
                    continue
            elif not (Path(u["directory"]) / "run.sh").is_file():
                blocked.append(dict(spec(u), conclusion="missing-runner", url=None))
                continue
        found = None
        for r in history:
            if r["id"] == current_run or r["status"] != "completed" or not trusted(r, api.repo, WORKFLOW):
                continue
            old = r["head_sha"]
            exact = same_inputs(old, current, paths)
            # Controller-only changes must not invalidate an unchanged proof runner.
            # When infrastructure differs, demand actual named endpoint evidence.
            proof_paths = sorted(set([u["directory"], *u.get("inputs", []), "lean-toolchain"] +
                (["docs/lean-compiler-lock.json", ".github/actions/setup-nightfall-lean/action.yml",
                  "scripts/nightfall_source_replay.py", "research/nightfall/formalization"] if "modules" in u else [])))
            if not exact and not same_inputs(old, current, proof_paths):
                continue
            try:
                old_units = validate(json.loads(git("show", f"{old}:{PLAN}")))
            except (subprocess.CalledProcessError, ValueError, KeyError):
                # Direct inventory intake has no separate plan file; recover the
                # effective unit from the original successful plan job instead.
                old_units = []
            if r["id"] not in job_cache:
                job_cache[r["id"]] = api.jobs(r["id"])
            if not any(spec(v) == spec(u) for v in old_units) and not recorded_plan_unit(api, job_cache[r["id"]], old, u):
                continue
            j = accepted_job(job_cache[r["id"]], "certify " + u["id"], "Replay")
            if j and job_evidence(api, r, j, u):
                found = receipt(r, j, u, current, paths if exact else proof_paths, True)
                found["verified_declarations"] = list(u["declarations"])
                break
        if not found:
            for legacy in u.get("legacy", []):
                r = api.get(f"/actions/runs/{legacy['run']}")
                old_paths = sorted(set(legacy["input_paths"] + [legacy["workflow"]])) if legacy.get("input_paths") else inputs(u, legacy["workflow"])
                if r["status"] != "completed" or not SHA.fullmatch(r.get("head_sha", "")) or not same_inputs(r["head_sha"], current, old_paths):
                    continue
                j = accepted_job(api.jobs(r["id"]), legacy["job"], legacy["step"])
                if j and (trusted(r, api.repo, legacy["workflow"]) or legacy_pr_verified(api, r, j, u, legacy["workflow"])) and job_evidence(api, r, j, u):
                    found = receipt(r, j, u, current, old_paths, True)
                    found["verified_declarations"] = list(u["declarations"])
                    break
        if found:
            reused.append(found)
        elif u.get("receipt_only"):
            blocked.append(dict(spec(u), conclusion="unverified-legacy-receipt", url=None))
        else:
            pending.append(spec(u))
    # Full inventory is mandatory, but an unavailable proof source must not suppress
    # independent runnable units. Closure still fails while any obligation is missing.
    return state()


def close(api, state, run_id):
    run = api.get(f"/actions/runs/{run_id}")
    if not trusted(run, api.repo, WORKFLOW) or run["head_sha"] != state["commit"]:
        raise RuntimeError("closure commit mismatch")
    jobs = api.jobs(run_id)
    records = list(state["reused"])
    outstanding = list(state.get("blocked", []))
    for u in state["pending"]:
        j = accepted_job(jobs, "certify " + u["id"], "Replay")
        if j and (not state.get("receipt_first") or job_evidence(api, run, j, u)):
            rec = receipt(run, j, u, state["commit"], inputs(u, WORKFLOW), False)
            if state.get("receipt_first"):
                rec["verified_declarations"] = list(u["declarations"])
            records.append(rec)
        else:
            j = next((j for j in jobs if job_named(j, "certify " + u["id"])), {})
            outstanding.append({"id": u["id"], "url": j.get("html_url"),
                                "conclusion": j.get("conclusion"), "declarations": u["declarations"]})
    contract = state.get("coverage", {})
    if state.get("receipt_first"):
        archive_errors = state.get("archive_errors", [])
    else:
        archived, archive_errors = verify_archive(api, contract) if contract.get("archived_receipts") else ([], [])
        records.extend(archived)
    coverage = coverage_result(api, contract, records)
    coverage["archive_errors"] = archive_errors
    # A failed redundant unit is not a missing theorem if another independently
    # verified unit supplies every required declaration. Preserve diagnostics.
    verified = set(coverage.get("verified_declarations", []))
    redundant = [r for r in outstanding if r.get("declarations") and
                 set(r["declarations"]) <= verified]
    outstanding = [r for r in outstanding if r not in redundant]
    certified = not outstanding and coverage["complete"]
    return {"schema": "nightfall-e2e-closure/v2", "manuscript": state["manuscript"],
            "commit": state["commit"], "run": run_id, "checked_units": records,
            "outstanding": outstanding, "resolved_redundant": redundant, "coverage": coverage,
            "status": "manuscript-e2e-certified" if certified else "incomplete",
            "scope": "Full manuscript inventory and original named Lean or exact comparator evidence; component success never passes E2E."}


def intake_doc(manuscript_id, plan_path=Path(PLAN), coverage_root=Path(COVERAGE_ROOT)):
    """One inventory is sufficient: no second hand-written replay manifest."""
    if not manuscript_id:
        return json.loads(plan_path.read_text())
    if not ID.fullmatch(manuscript_id):
        raise ValueError("Invalid manuscript ID")
    contract = json.loads((coverage_root / (manuscript_id + ".json")).read_text())
    if contract.get("coverage_id") != manuscript_id:
        raise ValueError("Manuscript inventory ID mismatch")
    validate_coverage(contract, contract)
    # Existing manuscript plans may supply additional source or legacy mappings.
    if plan_path.is_file():
        candidate = json.loads(plan_path.read_text())
        if candidate.get("coverage_id") == manuscript_id:
            validate_coverage(contract, candidate)
            return candidate
    return {"schema": "nightfall-e2e/v1", "manuscript": contract["manuscript"],
            "coverage_id": manuscript_id, "manuscript_sha256": contract["manuscript_sha256"],
            "units": contract.get("replay_units", [])}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["plan", "close", "audit"])
    p.add_argument("--coverage-file")
    args = p.parse_args()
    api = API()
    if args.mode == "audit":
        if not args.coverage_file:
            p.error("audit requires --coverage-file")
        report = audit_inventory(api, args.coverage_file)
        Path("e2e-closure.json").write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps(report,indent=2))
        if report["status"] != "manuscript-e2e-certified":
            raise SystemExit(1)
        return
    run = int(os.environ["GITHUB_RUN_ID"])
    if args.mode == "plan":
        state = plan(api, intake_doc(os.environ.get("MANUSCRIPT_ID", "")), git("rev-parse", "HEAD"), run)
        compact = lambda v: json.dumps(v, separators=(",", ":"))
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            print("state=" + compact(state), file=f)
            print("matrix=" + compact({"include": state["pending"]}), file=f)
            print("has_pending=" + str(bool(state["pending"])).lower(), file=f)
        print(json.dumps(state, indent=2))
    else:
        report = close(api, json.loads(os.environ["E2E_STATE"]), run)
        Path("e2e-closure.json").write_text(json.dumps(report, indent=2) + "\n")
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print("# Certification closure\n\n" + report["status"], file=f)
            for r in report["checked_units"]:
                print(f"- Checked {'(reused)' if r['reused'] else '(new)'}: [{r['id']}]({r['url']})", file=f)
            for r in report["outstanding"]:
                print(f"- Outstanding: {r['id']} — {r['conclusion']} ({r['url']})", file=f)
            c = report["coverage"]
            if c.get("error"):
                print("\nCoverage blocker: " + c["error"], file=f)
            for ob in c["missing"]:
                print(f"- Missing manuscript obligation: {ob['id']} ({ob['location']}): " + ", ".join(ob["declarations"]), file=f)
            for err in c.get("evidence_errors", []):
                print("- " + err, file=f)
            print("\n" + report["scope"], file=f)
        if report["status"] != "manuscript-e2e-certified":
            raise SystemExit(1)


if __name__ == "__main__":
    main()
