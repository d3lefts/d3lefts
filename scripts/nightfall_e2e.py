#!/usr/bin/env python3
"""Receipt-first orchestration of independent, self-contained Lean replay units."""
import argparse
import json
import os
import re
import subprocess
import urllib.request
from pathlib import Path

PLAN = ".nightfall/e2e.json"
WORKFLOW = ".github/workflows/nightfall-e2e-orchestrator.yml"
SCRIPT = "scripts/nightfall_e2e.py"
ID = re.compile(r"[a-z0-9][a-z0-9-]{0,63}\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def path(value):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", value):
        raise ValueError(f"invalid repository path: {value!r}")
    if any(p in (".", "..") for p in value.split("/")):
        raise ValueError(f"unsafe repository path: {value}")
    return value


def validate(doc):
    if doc.get("schema") != "nightfall-e2e/v1" or not isinstance(doc.get("manuscript"), str) or not doc["manuscript"].strip():
        raise ValueError("manifest must identify manuscript and schema")
    units = doc["units"]
    if not isinstance(units, list) or not 1 <= len(units) <= 64:
        raise ValueError("require 1–64 independent replay units")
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
        if u.get("receipt_only") and not u.get("legacy"):
            raise ValueError("receipt-only unit requires legacy reference")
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


def spec(u):
    return {k: u[k] for k in ("id", "directory", "declarations")} | {"inputs": sorted(u.get("inputs", []))}


def inputs(u, workflow):
    return sorted(set([u["directory"], *u.get("inputs", []), workflow] + ([SCRIPT] if workflow == WORKFLOW else [])))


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
        if j["name"] == name and j["conclusion"] == "success" and any(
            s["name"] == step and s["conclusion"] == "success" for s in j.get("steps", [])
        ):
            return j
    return None


class API:
    def __init__(self):
        self.repo = os.environ["GITHUB_REPOSITORY"]
        self.token = os.environ["GH_TOKEN"]

    def get(self, suffix):
        req = urllib.request.Request("https://api.github.com/repos/" + self.repo + suffix,
            headers={"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(req, timeout=45) as response:
            return json.load(response)

    def logs(self, job):
        return subprocess.check_output(["gh", "api", "--allow-escape-sequences", f"/repos/{self.repo}/actions/jobs/{job}/logs"], text=True)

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
    # Exact checkout SHA must appear as a standalone logged value, not in a command.
    log = api.logs(job["id"])
    lines = [re.sub(r"^\S+\s+", "", line).strip() for line in log.splitlines()]
    if run["head_sha"] not in lines:
        return False
    allow = {"propext", "Classical.choice", "Quot.sound"}
    for declaration in unit["declarations"]:
        matches = [re.fullmatch(r"'" + re.escape(declaration) + r"' depends on axioms: \[([^\]]*)\]", line) for line in lines]
        if not any(m and set(x.strip() for x in m.group(1).split(",") if x.strip()) <= allow for m in matches) and (
            f"'{declaration}' does not depend on any axioms" not in lines):
            return False
    return True


def receipt(run, job, unit, current, paths, reused):
    return {"id": unit["id"], "declarations": unit["declarations"], "run": run["id"],
            "job": job["id"], "attempt": job.get("run_attempt"), "url": job["html_url"], "source_commit": run["head_sha"],
            "input_objects": fingerprint(current, paths), "reused": reused}


def plan(api, doc, current, current_run):
    units = validate(doc)
    this = api.get(f"/actions/runs/{current_run}")
    if not trusted(this, api.repo, WORKFLOW) or this["head_sha"] != current:
        raise RuntimeError("controller must run on exact same-repository push/dispatch commit")
    from urllib.parse import urlencode
    query = urlencode({"branch": this["head_branch"], "per_page": 100})
    history = api.get(f"/actions/workflows/{this['workflow_id']}/runs?{query}")["workflow_runs"]
    pending, reused = [], []
    job_cache = {}
    for u in units:
        paths = inputs(u, WORKFLOW)
        fingerprint(current, paths)
        if not u.get("receipt_only") and not (Path(u["directory"]) / "run.sh").is_file():
            raise ValueError("missing run.sh for " + u["id"])
        found = None
        for r in history:
            if r["id"] == current_run or r["status"] != "completed" or not trusted(r, api.repo, WORKFLOW):
                continue
            old = r["head_sha"]
            if not same_inputs(old, current, paths):
                continue
            try:
                old_units = validate(json.loads(git("show", f"{old}:{PLAN}")))
            except (subprocess.CalledProcessError, ValueError, KeyError):
                continue
            if not any(spec(v) == spec(u) for v in old_units):
                continue
            if r["id"] not in job_cache:
                job_cache[r["id"]] = api.jobs(r["id"])
            j = accepted_job(job_cache[r["id"]], "certify " + u["id"], "Replay")
            if j:
                found = receipt(r, j, u, current, paths, True)
                break
        if not found:
            for legacy in u.get("legacy", []):
                r = api.get(f"/actions/runs/{legacy['run']}")
                old_paths = sorted(set(legacy["input_paths"] + [legacy["workflow"]])) if legacy.get("input_paths") else inputs(u, legacy["workflow"])
                if r["status"] != "completed" or not same_inputs(r["head_sha"], current, old_paths):
                    continue
                j = accepted_job(api.jobs(r["id"]), legacy["job"], legacy["step"])
                if j and (trusted(r, api.repo, legacy["workflow"]) or legacy_pr_verified(api, r, j, u, legacy["workflow"])):
                    found = receipt(r, j, u, current, old_paths, True)
                    break
        if found:
            reused.append(found)
        elif u.get("receipt_only"):
            raise RuntimeError("Unverified receipt-only unit: " + u["id"] + "; no duplicate replay launched")
        else:
            pending.append(spec(u))
    return {"manuscript": doc["manuscript"], "commit": current, "pending": pending, "reused": reused}


def close(api, state, run_id):
    run = api.get(f"/actions/runs/{run_id}")
    if not trusted(run, api.repo, WORKFLOW) or run["head_sha"] != state["commit"]:
        raise RuntimeError("closure commit mismatch")
    jobs = api.jobs(run_id)
    records = list(state["reused"])
    outstanding = []
    for u in state["pending"]:
        j = accepted_job(jobs, "certify " + u["id"], "Replay")
        if j:
            records.append(receipt(run, j, u, state["commit"], inputs(u, WORKFLOW), False))
        else:
            j = next((j for j in jobs if j["name"] == "certify " + u["id"]), {})
            outstanding.append({"id": u["id"], "url": j.get("html_url"),
                                "conclusion": j.get("conclusion"), "declarations": u["declarations"]})
    return {"schema": "nightfall-e2e-closure/v1", "manuscript": state["manuscript"],
            "commit": state["commit"], "run": run_id, "checked_units": records,
            "outstanding": outstanding, "status": "incomplete" if outstanding else "all-declared-units-checked",
            "scope": "Replay coverage of declared independent units; manuscript-to-declaration mapping must be reviewed separately."}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["plan", "close"])
    args = p.parse_args()
    api = API()
    run = int(os.environ["GITHUB_RUN_ID"])
    if args.mode == "plan":
        state = plan(api, json.loads(Path(PLAN).read_text()), git("rev-parse", "HEAD"), run)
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
            print("\n" + report["scope"], file=f)
        if report["outstanding"]:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
