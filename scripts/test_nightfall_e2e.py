import copy
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import nightfall_e2e as e
from nightfall_source_replay import dependency_order, resolve_dependencies, repository_source_roots, repair_marked_proofs

U = {"id": "wave-1", "directory": "research/nightfall/unit", "declarations": ["Example.theorem"], "inputs": ["lean-toolchain"]}
D = {"schema": "nightfall-e2e/v1", "manuscript": "example", "units": [U]}

def coverage_for(units):
    return {"baseline_commit":"b"*40,"baseline_sha256":"c"*64,"path":"example.json",
            "manuscript_sha256":"d"*64,"review_reference":"review",
            "obligations":[{"id":u["id"],"location":u["id"],"declarations":u["declarations"]} for u in units]}
GOOD = {"name": "certify wave-1", "conclusion": "success", "steps": [{"name": "Replay", "conclusion": "success"}]}

GOOD = {"name": "certify wave-1", "conclusion": "success", "steps": [{"name": "Replay", "conclusion": "success"}]}

class ControllerTests(unittest.TestCase):
    def test_manifest(self):
        self.assertEqual(e.validate(D), [U])
        for bad in ("../bad", "/tmp", "research/nightfall/../bad"):
            d = copy.deepcopy(D)
            d["units"][0]["directory"] = bad
            with self.assertRaises(ValueError):
                e.validate(d)
        d = copy.deepcopy(D)
        d["units"].append(U)
        with self.assertRaises(ValueError):
            e.validate(d)

    def test_success_requires_exact_job_and_step(self):
        self.assertEqual(e.accepted_job([GOOD], "certify wave-1", "Replay"), GOOD)
        for conclusion in ("failure", "cancelled", "skipped", None):
            j = copy.deepcopy(GOOD)
            j["steps"][0]["conclusion"] = conclusion
            self.assertIsNone(e.accepted_job([j], "certify wave-1", "Replay"))
        self.assertIsNone(e.accepted_job([GOOD], "certify wave-2", "Replay"))
        j = copy.deepcopy(GOOD)
        j["conclusion"] = "failure"
        self.assertIsNone(e.accepted_job([j], "certify wave-1", "Replay"))

    def test_source_identity(self):
        prev = os.getcwd()
        with tempfile.TemporaryDirectory() as temp:
            try:
                os.chdir(temp)
                def g(*args):
                    return subprocess.check_output(["git", *args], text=True).strip()
                g("init", "-q")
                g("config", "user.email", "test@example.invalid")
                g("config", "user.name", "test")
                Path("unit").mkdir()
                Path("unit/proof.lean").write_text("original")
                Path("lock").write_text("pin")
                g("add", ".")
                g("commit", "-qm", "initial")
                first = g("rev-parse", "HEAD")
                Path("unrelated").write_text("not an input")
                g("add", ".")
                g("commit", "-qm", "unrelated")
                second = g("rev-parse", "HEAD")
                self.assertTrue(e.same_inputs(first, second, ["unit", "lock"]))
                Path("unit/proof.lean").write_text("changed")
                g("commit", "-qam", "proof changed")
                third = g("rev-parse", "HEAD")
                self.assertFalse(e.same_inputs(first, third, ["unit", "lock"]))
                self.assertFalse(e.same_inputs(first, second, ["missing"]))
            finally:
                os.chdir(prev)

    def test_reject_wrong_source(self):
        run = {"head_repository": {"full_name": "owner/repo"}, "head_sha": "a"*40,
               "event": "push", "path": e.WORKFLOW}
        self.assertTrue(e.trusted(run, "owner/repo", e.WORKFLOW))
        self.assertFalse(e.trusted(run, "other/repo", e.WORKFLOW))
        self.assertFalse(e.trusted(dict(run, event="pull_request"), "owner/repo", e.WORKFLOW))

    def test_partial_closure(self):
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                return {"id": 5, "head_repository": {"full_name": self.repo}, "head_sha": "a"*40,
                        "event": "push", "path": e.WORKFLOW}
            def jobs(self, run):
                return [dict(GOOD, id=123, html_url="https://example.invalid/job/123")]
        missing = dict(U, id="wave-2")
        state = {"manuscript": "example", "commit": "a"*40, "pending": [U, missing], "reused": []}
        with patch.object(e, "fingerprint", return_value={"unit": "hash"}):
            r = e.close(Fake(), state, 5)
        self.assertEqual(r["status"], "incomplete")
        self.assertEqual(r["checked_units"][0]["job"], 123)
        self.assertEqual(r["outstanding"][0]["id"], "wave-2")

    def test_planner_reuses_partial_success_and_invalidates_changed_input(self):
        current, old = "a"*40, "b"*40
        unit2 = dict(U, id="wave-2", declarations=["Example.second"])
        doc = dict(D, units=[U, unit2])
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                base = {"head_repository": {"full_name": self.repo}, "event": "push",
                        "path": e.WORKFLOW, "workflow_id": 77, "head_branch": "nightfall/e2e-example"}
                if suffix == "/actions/runs/5":
                    return dict(base, id=5, head_sha=current, status="in_progress")
                return {"workflow_runs": [dict(base, id=4, head_sha=old, status="completed", conclusion="failure")]}
            def jobs(self, run):
                return [dict(GOOD, id=123, html_url="https://example.invalid/job/123"),
                        dict(GOOD, name="certify wave-2", conclusion="failure", id=124)]
        import json
        with patch.object(e, "load_coverage", return_value=coverage_for(doc["units"])), \
             patch.object(e, "job_evidence", return_value=True), \
             patch.object(e, "fingerprint", return_value={"unit": "hash"}), \
             patch.object(e.Path, "is_file", return_value=True), \
             patch.object(e, "git", return_value=json.dumps(doc)), \
             patch.object(e, "same_inputs", return_value=True):
            r = e.plan(Fake(), doc, current, 5)
            self.assertEqual([v["id"] for v in r["reused"]], ["wave-1"])
            self.assertEqual([v["id"] for v in r["pending"]], ["wave-2"])
        with patch.object(e, "load_coverage", return_value=coverage_for(doc["units"])), \
             patch.object(e, "job_evidence", return_value=True), \
             patch.object(e, "fingerprint", return_value={"unit": "hash"}), \
             patch.object(e.Path, "is_file", return_value=True), \
             patch.object(e, "same_inputs", return_value=False):
            r = e.plan(Fake(), doc, current, 5)
            self.assertEqual(r["reused"], [])
            self.assertEqual([v["id"] for v in r["pending"]], ["wave-1", "wave-2"])

    def test_legacy_reuse_needs_exact_original_workflow_and_success(self):
        current, old = "a"*40, "b"*40
        workflow = ".github/workflows/legacy.yml"
        unit = dict(U, legacy=[{"run": 9, "workflow": workflow, "job": "new-endpoints", "step": "Compare"}])
        doc = dict(D, units=[unit])
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                base = {"head_repository": {"full_name": self.repo}, "event": "push",
                        "workflow_id": 77, "head_branch": "nightfall/e2e-example"}
                if suffix == "/actions/runs/5":
                    return dict(base, id=5, head_sha=current, status="in_progress", path=e.WORKFLOW)
                if suffix == "/actions/runs/9":
                    return dict(base, id=9, head_sha=old, status="completed", path=workflow)
                return {"workflow_runs": []}
            def jobs(self, run):
                return [{"name": "new-endpoints", "id": 91, "html_url": "https://example.invalid/job/91",
                         "conclusion": "success", "steps": [{"name": "Compare", "conclusion": "success"}]}]
        with patch.object(e, "load_coverage", return_value=coverage_for(doc["units"])), \
             patch.object(e, "job_evidence", return_value=True), \
             patch.object(e, "fingerprint", return_value={"unit": "hash"}), \
             patch.object(e.Path, "is_file", return_value=True), \
             patch.object(e, "same_inputs", return_value=True):
            r = e.plan(Fake(), doc, current, 5)
            self.assertEqual(r["pending"], [])
            self.assertEqual(r["reused"][0]["run"], 9)
        with patch.object(e, "load_coverage", return_value=coverage_for(doc["units"])), \
             patch.object(e, "job_evidence", return_value=True), \
             patch.object(e, "fingerprint", return_value={"unit": "hash"}), \
             patch.object(e.Path, "is_file", return_value=True), \
             patch.object(e, "same_inputs", return_value=False):
            r = e.plan(Fake(), doc, current, 5)
            self.assertEqual(r["reused"], [])
            self.assertEqual(r["pending"][0]["id"], "wave-1")

    def test_actual_shuffle_subset_cannot_pass_e2e(self):
        # Reproduces the first shuffle pilot: both declared units green, no independent
        # manuscript inventory. Old close() returned success for this very pattern.
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                return {"id": 5, "head_repository": {"full_name": self.repo}, "head_sha": "a"*40,
                        "event": "push", "path": e.WORKFLOW}
            def jobs(self, run):
                return []
        state = {"manuscript": "Shuffle v2.1 — scoped controller integration",
                 "commit": "a"*40, "pending": [],
                 "reused": [{"id":"graph-core","declarations":["Nightfall.Shuffle.Graph.certified_counts"]},
                            {"id":"graph-semantics","declarations":["Nightfall.Shuffle.Graph.exactMatch_correct"]}]}
        report = e.close(Fake(), state, 5)
        self.assertEqual(report["outstanding"], [])
        self.assertEqual(report["status"], "incomplete")
        self.assertFalse(report["coverage"]["complete"])

    def test_missing_obligation_wrong_axiom_and_complete_positive_control(self):
        class Fake:
            def logs(self, job):
                return self.evidence[job]
        api = Fake()
        api.evidence = {1: "'Example.upper' depends on axioms: [propext, Quot.sound]",
                        2: "'Example.lower' depends on axioms: [sorryAx]"}
        coverage = {"baseline_commit":"b"*40,"baseline_sha256":"c"*64,
                    "path":".nightfall/coverage/example.json","manuscript_sha256":"d"*64,
                    "review_reference":"reviewed inventory",
                    "obligations":[{"id":"upper","location":"Theorem 1 upper","declarations":["Example.upper"]},
                                   {"id":"lower","location":"Theorem 1 lower","declarations":["Example.lower"]}]}
        upper = {"job":1,"declarations":["Example.upper"]}
        lower = {"job":2,"declarations":["Example.lower"]}
        for records in ([upper], [upper,lower]):
            out = e.coverage_result(api,coverage,records)
            self.assertFalse(out["complete"])
            self.assertEqual([x["id"] for x in out["missing"]],["lower"])
        api.evidence[2] = "2026-11-30T08:00:00Z 'Example.lower' depends on axioms: [Classical.choice]"
        self.assertTrue(e.coverage_result(api,coverage,[upper,lower])["complete"])
        self.assertFalse(e.named_evidence("echo \"'Example.lower' does not depend on any axioms\"", "Example.lower"))

    def test_independent_inventory_bound_to_exact_manuscript(self):
        doc = {"coverage_id":"example","manuscript":"Example v1","manuscript_sha256":"d"*64}
        contract = dict(doc,schema="nightfall-manuscript-coverage/v1",review_reference="review reference",
                        obligations=[{"id":"upper","location":"Theorem 1","declarations":["Example.upper"]}])
        self.assertEqual(e.validate_coverage(contract,doc),contract["obligations"])
        for bad in (dict(doc,manuscript_sha256="e"*64),dict(doc,manuscript="Example v2")):
            with self.assertRaises(ValueError):
                e.validate_coverage(contract,bad)
        for obligations in ([],[{"id":"upper","location":"Theorem 1","declarations":[]}]):
            with self.assertRaises(ValueError):
                e.validate_coverage(dict(contract,obligations=obligations),doc)
        import base64,json
        class Fake:
            def get(self,suffix):
                if suffix == "/branches/main":
                    return {"commit":{"sha":"b"*40}}
                self.last = suffix
                return {"content":base64.b64encode(json.dumps(contract).encode()).decode()}
        api = Fake()
        got=e.load_coverage(api,doc)
        self.assertEqual(api.last,"/contents/.nightfall/coverage/example.json?ref="+"b"*40)
        self.assertEqual(got["obligations"],contract["obligations"])
        self.assertIn("error",e.load_coverage(api,{}))

    def test_registered_inventory_accepts_only_additive_branch_receipts(self):
        import base64, json
        doc = {"coverage_id": "example", "manuscript": "Example v1",
               "manuscript_sha256": "d"*64}
        old = {"run": 7, "job": 70, "declarations": ["Example.theorem"]}
        new = {"run": 8, "job": 80, "declarations": ["Example.theorem"]}
        baseline = dict(doc, schema="nightfall-manuscript-coverage/v1",
                        review_reference="review", obligations=coverage_for([U])["obligations"],
                        lean_source_commit="c"*40, archived_receipts=[old])
        class Fake:
            def get(self, suffix):
                if suffix == "/branches/main":
                    return {"commit": {"sha": "b"*40}}
                return {"content": base64.b64encode(json.dumps(baseline).encode()).decode()}
        local = dict(baseline, archived_receipts=[new, new])
        with patch.object(e.Path, "is_file", return_value=True), \
             patch.object(e, "git", side_effect=["a"*40, json.dumps(local)]):
            got = e.load_coverage(Fake(), doc)
        self.assertEqual(got["baseline_commit"], "b"*40)
        self.assertEqual(got["receipt_source_commit"], "a"*40)
        self.assertEqual(got["archived_receipts"], [old, new])
        self.assertEqual(got["obligations"], baseline["obligations"])
        for bad in (dict(local, obligations=[]), dict(local, lean_source_commit="f"*40),
                    dict(local, review_reference="changed"), dict(local, archived_receipts="invalid")):
            with patch.object(e.Path, "is_file", return_value=True), \
                 patch.object(e, "git", side_effect=["a"*40, json.dumps(bad)]):
                got = e.load_coverage(Fake(), doc)
            self.assertEqual(got["archived_receipts"], [old])
            self.assertIsNone(got["receipt_source_commit"])

    def test_full_closure_only_when_inventory_and_named_evidence_pass(self):
        class Fake:
            repo="owner/repo"
            def get(self,suffix):
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW}
            def jobs(self,run):
                return []
            def logs(self,job):
                return "'Example.theorem' depends on axioms: [propext]"
        coverage={"baseline_commit":"b"*40,"baseline_sha256":"c"*64,"path":"example.json",
                  "manuscript_sha256":"d"*64,"review_reference":"review",
                  "obligations":[{"id":"theorem","location":"Theorem 1","declarations":["Example.theorem"]}]}
        state={"manuscript":"Example","commit":"a"*40,"pending":[],
               "reused":[{"job":1,"declarations":["Example.theorem"]}],"coverage":coverage}
        self.assertEqual(e.close(Fake(),state,5)["status"],"manuscript-e2e-certified")
        self.assertEqual(e.close(Fake(),dict(state,reused=[]),5)["status"],"incomplete")

    def test_inventory_auto_adds_omitted_runnable_units(self):
        second = dict(U, id="wave-2", declarations=["Example.second"])
        coverage={"replay_units":[U,second]}
        self.assertEqual([x["id"] for x in e.expand_units(D,coverage)],["wave-1","wave-2"])
        bad=dict(U, declarations=["Example.unrelated"])
        with self.assertRaises(ValueError):
            e.expand_units(dict(D,units=[bad]),coverage)
        self.assertEqual(e.expand_units(D,{}),[U])

    def test_legacy_pr_requires_exact_checkout_and_named_output(self):
        run={"head_repository":{"full_name":"owner/repo"},"head_sha":"a"*40,
             "event":"pull_request","path":".github/workflows/legacy.yml"}
        class Fake:
            repo="owner/repo"
            def logs(self,job):
                return self.log
        api=Fake()
        api.log="2026-11-30T08:00:00Z "+"a"*40+"\n2026-11-30T08:00:01Z 'Example.theorem' depends on axioms: [propext]"
        with patch.object(e,"git",return_value="ref: github.event.pull_request.head.sha"):
            self.assertTrue(e.legacy_pr_verified(api,run,{"id":1},U,run["path"]))
            api.log=api.log.replace("a"*40,"b"*40)
            self.assertFalse(e.legacy_pr_verified(api,run,{"id":1},U,run["path"]))

    def test_auto_added_unit_reusable_from_actual_original_plan(self):
        import json
        second = dict(U, id="wave-2", declarations=["Example.second"])
        class Fake:
            def logs(self,job):
                return self.log
        api=Fake()
        old="b"*40
        state={"manuscript":"Example","commit":old,"pending":[second],"reused":[]}
        api.log="\n".join("2026-11-30T08:00:00Z "+line for line in json.dumps(state,indent=2).splitlines())
        jobs=[{"name":"plan","id":1,"conclusion":"success"}]
        self.assertTrue(e.recorded_plan_unit(api,jobs,old,second))
        self.assertFalse(e.recorded_plan_unit(api,jobs,"c"*40,second))
        self.assertFalse(e.recorded_plan_unit(api,jobs,old,dict(second,declarations=["Example.wrong"])))
        self.assertFalse(e.recorded_plan_unit(api,[],old,second))

    def test_archive_recovery_ignores_current_branch_and_controller_revision(self):
        class Fake:
            repo="owner/repo"
            def get(self,suffix):
                return {"id":9,"head_repository":{"full_name":self.repo},"head_sha":"b"*40,
                        "path":".github/workflows/old.yml","event":"pull_request",
                        "status":"completed","conclusion":"failure"}
            def jobs(self,run):
                return [dict(GOOD,id=123,name="old",html_url="https://example.invalid/job/123")]
            def logs(self,job):
                return "2026-11-30T08:00:00Z "+"b"*40+"\nLean (version 4.36.0-rc2, x86_64, commit "+"c"*40+", Release)\n'Example.theorem' depends on axioms: [propext]"
        api=Fake()
        ref={"run":9,"job":123,"name":"old","step":"Replay","source_commit":"b"*40,
             "workflow":".github/workflows/old.yml","declarations":["Example.theorem"]}
        contract={"lean_source_commit":"c"*40,"obligations":[{"declarations":["Example.theorem"]}],
                  "archived_receipts":[ref]}
        records,errors=e.verify_archive(api,contract)
        self.assertEqual(errors,[])
        self.assertEqual(records[0]["source_commit"],"b"*40)
        self.assertTrue(records[0]["archived"])
        records,errors=e.verify_archive(api,dict(contract,archived_receipts=[dict(ref,source_commit="d"*40)]))
        self.assertEqual(records,[])
        self.assertTrue(errors)

    def test_reviewed_legacy_receipt_reuse_is_not_date_dependent(self):
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                return {"id": 9, "head_repository": {"full_name": self.repo},
                        "head_sha": "b"*40, "path": ".github/workflows/old.yml",
                        "event": "push", "status": "completed",
                        "created_at": "2026-11-30T22:23:44Z"}
            def jobs(self, run):
                return [dict(GOOD, id=123, name="old",
                             html_url="https://example.invalid/job/123")]
            def logs(self, job):
                return ("b"*40 + "\nLean (version 4.36.0-rc2, x86_64, commit " +
                        "c"*40 + ", Release)\n'Example.theorem' depends on axioms: [propext]")
        api = Fake()
        ref = {"run": 9, "job": 123, "name": "old", "step": "Replay",
               "source_commit": "b"*40, "workflow": ".github/workflows/old.yml",
               "declarations": ["Example.theorem"]}
        contract = {"lean_source_commit": "c"*40, "legacy_archive_only": True,
                    "obligations": [{"declarations": ["Example.theorem"]}],
                    "archived_receipts": [ref]}
        records, errors = e.verify_archive(api, contract)
        self.assertEqual(errors, [])
        self.assertEqual(records[0]["declarations"], ["Example.theorem"])
        for bad in (dict(contract, lean_source_commit="d"*40),
                    dict(contract, obligations=[{"declarations": ["Example.other"]}])):
            records, errors = e.verify_archive(api, bad)
            self.assertEqual(records, [])
            self.assertTrue(errors)
        with patch.object(api, "logs", return_value=api.logs(123).replace("propext", "sorryAx")):
            records, errors = e.verify_archive(api, contract)
            self.assertEqual(records, [])
            self.assertTrue(errors)

    def test_zero_replay_units_valid_for_archive_only(self):
        self.assertEqual(e.validate(dict(D,units=[])),[])


    def test_lake_wrapped_axioms_and_comparator_evidence(self):
        line = "2026-11-30T08:49:21.000Z info: Solution.lean:162:0: 'Example.theorem' depends on axioms: [propext,\n2026-11-30T08:49:21.001Z  Classical.choice,\n2026-11-30T08:49:21.002Z  Quot.sound]"
        self.assertTrue(e.named_evidence(line, "Example.theorem"))
        self.assertFalse(e.named_evidence(line.replace("Quot.sound", "sorryAx"), "Example.theorem"))
        self.assertFalse(e.named_evidence(line[:-1], "Example.theorem"))
        self.assertFalse(e.named_evidence("echo "+line, "Example.theorem"))
        cfg = {"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["Example.theorem"],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}
        runner = 'set -euo pipefail\ncp -a "$src/project" "$work/project"\ncd "$work/project"\nlake comparator --paranoid\ngrep -F "Your solution is okay!"'
        log = "\n".join(["Exporting #[Example.theorem, propext] from Challenge","Exporting #[Example.theorem, propext] from Solution",*[k+" kernel accepts the solution" for k in e.COMPARATOR_KERNELS],"Your solution is okay!"])
        self.assertTrue(e.comparator_evidence(log,cfg,runner,["Example.theorem"]))
        self.assertFalse(e.comparator_evidence(log.replace("nanoda kernel accepts the solution","nanoda kernel rejected"),cfg,runner,["Example.theorem"]))
        self.assertFalse(e.comparator_evidence(log,dict(cfg,permitted_axioms=["sorryAx"]),runner,["Example.theorem"]))
        self.assertFalse(e.comparator_evidence(log,cfg,runner,["Example.missing"]))
        self.assertFalse(e.comparator_evidence(log.replace("from Solution","from Fake"),cfg,runner,["Example.theorem"]))
        self.assertFalse(e.comparator_evidence(log,cfg,"echo 'Your solution is okay!'",["Example.theorem"]))

    def test_close_uses_verified_archive_records(self):
        class Fake:
            repo="owner/repo"
            def get(self,suffix):
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW}
            def jobs(self,run):
                return []
        coverage={"baseline_commit":"b"*40,"baseline_sha256":"c"*64,"path":"example.json",
                  "manuscript_sha256":"d"*64,"review_reference":"review",
                  "obligations":[{"id":"theorem","location":"Theorem 1","declarations":["Example.theorem"]}],
                  "archived_receipts":[{"job":7}]}
        state={"manuscript":"Example","commit":"a"*40,"pending":[],"reused":[],"coverage":coverage}
        with patch.object(e,"verify_archive",return_value=([{"job":7,"archived":True,"declarations":["Example.theorem"]}],[])):
            self.assertEqual(e.close(Fake(),state,5)["status"],"manuscript-e2e-certified")
        with patch.object(e,"verify_archive",return_value=([],[{"job":7,"error":"missing"}])):
            self.assertEqual(e.close(Fake(),state,5)["status"],"incomplete")

    def test_current_comparator_receipt_is_bound_to_original_source_and_pin(self):
        import base64,json
        record={"source_commit":"a"*40,"directory":"research/nightfall/unit","declarations":["Example.theorem"]}
        cfg={"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["Example.theorem"],"permitted_axioms":["propext"]}
        runner='set -euo pipefail\ncp -a "$src/project" "$work/project"\ncd "$work/project"\nlake comparator --paranoid\ngrep -F "Your solution is okay!"'
        class Fake:
            def get(self,suffix):
                if not suffix.endswith("?ref="+"a"*40):
                    raise AssertionError(suffix)
                data=json.dumps(cfg) if "comparator.json" in suffix else (json.dumps({"lean_source_commit":"b"*40}) if "release-lock.json" in suffix else runner)
                return {"content":base64.b64encode(data.encode()).decode()}
        log="\n".join(["a"*40,"Lean (version 4.36.0-rc2, x86_64, commit "+"b"*40+", Release)","Exporting #[Example.theorem, propext] from Challenge","Exporting #[Example.theorem, propext] from Solution","Your solution is okay!"]+[k+" kernel accepts the solution" for k in e.COMPARATOR_KERNELS])
        self.assertEqual(e.verified_names(Fake(),record,log),{"Example.theorem"})
        self.assertEqual(e.verified_names(Fake(),record,log.replace("nanoda kernel accepts the solution","")),set())
        self.assertEqual(e.verified_names(Fake(),record,log.replace("a"*40,"c"*40)),set())

    def test_reusable_engine_job_names(self):
        self.assertEqual(e.accepted_job([dict(GOOD,name="certification / certify wave-1")],"certify wave-1","Replay")["conclusion"],"success")
        self.assertIsNone(e.accepted_job([dict(GOOD,name="unrelated / certify wave-1")],"certify wave-1","Replay"))

    def test_receipt_first_returns_without_history_or_replay_for_complete_manuscript(self):
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                if suffix != "/actions/runs/5":
                    raise AssertionError("unnecessary history or source query: "+suffix)
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW}
        contract = dict(coverage_for([U]), archived_receipts=[{"job":7}])
        rec = {"job":7,"archived":True,"declarations":U["declarations"]}
        with patch.object(e,"load_coverage",return_value=contract), \
             patch.object(e,"verify_archive",return_value=([rec],[])), \
             patch.object(e,"expand_units",side_effect=AssertionError("do not plan new compilation")):
            state = e.plan(Fake(),dict(D,units=[]),"a"*40,5)
        self.assertEqual(state["pending"],[])
        self.assertEqual(state["blocked"],[])
        self.assertEqual(state["reused"],[rec])

    def test_missing_inventory_blocks_but_unmapped_obligation_does_not_block_replay(self):
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW}
        with patch.object(e,"load_coverage",return_value={"error":"missing canonical inventory"}):
            state=e.plan(Fake(),D,"a"*40,5)
        self.assertEqual(state["pending"],[])
        self.assertTrue(state["blocked"])
        second = dict(U,id="second",declarations=["Example.other"])
        with patch.object(e,"load_coverage",return_value=coverage_for([U,second])), \
             patch.object(e,"workflow_history",return_value=[]), \
             patch.object(e,"fingerprint",return_value={"unit":"hash"}), \
             patch.object(e.Path,"is_file",return_value=True):
            state=e.plan(Fake(),D,"a"*40,5)
        self.assertEqual([u["id"] for u in state["pending"]],["wave-1"])
        self.assertEqual([u["id"] for u in state["blocked"]],["second"])

    def test_redundant_failed_unit_does_not_veto_complete_named_coverage(self):
        class Fake:
            repo = "owner/repo"
            def get(self, suffix):
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW}
            def jobs(self, run):
                return []
        state = {"manuscript":"Example","commit":"a"*40,"pending":[],
                 "reused":[],"blocked":[dict(U,conclusion="missing-source",url=None)],
                 "coverage":{},"receipt_first":True}
        with patch.object(e,"coverage_result",return_value={"complete":True,
                          "verified_declarations":U["declarations"]}):
            self.assertEqual(e.close(Fake(),state,5)["status"],"manuscript-e2e-certified")
        with patch.object(e,"coverage_result",return_value={"complete":False,
                          "verified_declarations":[]}):
            self.assertEqual(e.close(Fake(),state,5)["status"],"incomplete")

    def test_planner_rejects_green_without_named_evidence_and_ignores_unrelated_units(self):
        current, old = "a"*40, "b"*40
        unrelated = dict(U,id="unrelated",declarations=["Example.unrelated"])
        doc = dict(D,units=[U,unrelated])
        class Fake:
            repo="owner/repo"
            def get(self,suffix):
                base={"head_repository":{"full_name":self.repo},"event":"push","path":e.WORKFLOW,
                      "workflow_id":77,"head_branch":"nightfall/e2e-example"}
                if suffix=="/actions/runs/5":
                    return dict(base,id=5,head_sha=current,status="in_progress")
                return {"workflow_runs":[dict(base,id=4,head_sha=old,status="completed")]}
            def jobs(self,run):
                return [dict(GOOD,id=123,html_url="https://example.invalid/job/123")]
        import json
        with patch.object(e,"load_coverage",return_value=coverage_for([U])), \
             patch.object(e,"fingerprint",return_value={"unit":"hash"}), \
             patch.object(e.Path,"is_file",return_value=True), \
             patch.object(e,"git",return_value=json.dumps(doc)), \
             patch.object(e,"same_inputs",return_value=True), \
             patch.object(e,"job_evidence",return_value=False):
            state=e.plan(Fake(),doc,current,5)
        self.assertEqual(state["reused"],[])
        self.assertEqual([u["id"] for u in state["pending"]],["wave-1"])

    def test_history_search_pages_beyond_first_hundred(self):
        class Fake:
            def get(self,suffix):
                if suffix.endswith("&page=1"):
                    return {"workflow_runs":[{"id":i} for i in range(100)]}
                if suffix.endswith("&page=2"):
                    return {"workflow_runs":[{"id":901}]}
                raise AssertionError(suffix)
        rows=list(e.workflow_history(Fake(),{"workflow_id":7,"head_branch":"test"}))
        self.assertEqual(len(rows),101)
        self.assertEqual(rows[-1]["id"],901)

    def test_complete_mapping_with_missing_source_preserves_independent_replay(self):
        second = dict(U, id="second", directory="research/nightfall/missing",
                      declarations=["Example.other"])
        doc = dict(D,units=[U,second])
        class Fake:
            repo="owner/repo"
            def get(self,suffix):
                return {"id":5,"head_repository":{"full_name":self.repo},"head_sha":"a"*40,
                        "event":"push","path":e.WORKFLOW,"workflow_id":77,"head_branch":"nightfall/e2e-example"}
            def jobs(self,run):
                return []
        def fp(commit,paths):
            if second["directory"] in paths:
                raise subprocess.CalledProcessError(1,"git")
            return {"unit":"hash"}
        with patch.object(e,"load_coverage",return_value=coverage_for([U,second])), \
             patch.object(e,"workflow_history",return_value=[]), \
             patch.object(e,"fingerprint",side_effect=fp), \
             patch.object(e.Path,"is_file",return_value=True):
            state=e.plan(Fake(),doc,"a"*40,5)
        self.assertEqual([u["id"] for u in state["pending"]],["wave-1"])
        self.assertEqual([u["id"] for u in state["blocked"]],["second"])
        with patch.object(e,"coverage_result",return_value={"complete":False,"missing":[{"id":"second"}]}):
            self.assertEqual(e.close(Fake(),state,5)["status"],"incomplete")

    def test_source_runner_recovers_transitive_imports_and_ignores_comments(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Core.lean").write_text("import Mathlib\n")
            pinned = root / "pinned"
            pinned.mkdir()
            (pinned / "Mathlib.olean").touch()
            (root / "Middle.lean").write_text("import Core\n")
            (root / "Terminal.lean").write_text("/- /- nested -/\nimport Ghost\n-/\nimport Middle\n-- import Ghost\n")
            (root / "Ghost.lean").write_text("import Terminal\n")
            self.assertEqual(dependency_order(root, ["Terminal", "Core"], external=[pinned]),
                             ["Core", "Middle", "Terminal"])
            (root / "Core.lean").write_text("import Terminal\n")
            with self.assertRaisesRegex(ValueError, "Cyclic"):
                dependency_order(root, ["Terminal"])

    def test_shared_resolver_reproduces_vendor_import_failure_and_fix(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            project, shared, vendor, pinned = [root / n for n in ("project", "shared", "vendor", "pinned")]
            for p in (project, shared, vendor / "AaronsonAmbainis", pinned):
                p.mkdir(parents=True)
            (project / "Main.lean").write_text("import ProductSpaceTwoSidedBridge\n")
            (shared / "ProductSpaceTwoSidedBridge.lean").write_text("import AaronsonAmbainis.DetTheorem\n")
            (vendor / "AaronsonAmbainis/DetTheorem.lean").write_text("import Mathlib\n")
            (pinned / "Mathlib.olean").touch()
            with self.assertRaisesRegex(FileNotFoundError, "Main -> ProductSpaceTwoSidedBridge -> AaronsonAmbainis.DetTheorem"):
                resolve_dependencies(project, ["Main"], [shared], [pinned])
            order, sources, objects, edges = resolve_dependencies(project, ["Main"], [shared, vendor], [pinned])
            self.assertEqual(order, ["AaronsonAmbainis.DetTheorem", "ProductSpaceTwoSidedBridge", "Main"])
            self.assertEqual(sources["AaronsonAmbainis.DetTheorem"], vendor / "AaronsonAmbainis/DetTheorem.lean")
            self.assertEqual(objects, {"Mathlib": pinned / "Mathlib.olean"})
            self.assertEqual(edges["Main"], ["ProductSpaceTwoSidedBridge"])

    def test_shared_resolver_fails_closed_on_conflicts_missing_and_shadow(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            project, a, b, pinned = [root / n for n in ("project", "a", "b", "pinned")]
            for p in (project, a, b, pinned):
                p.mkdir()
            (project / "Main.lean").write_text("import Dep\n")
            (a / "Dep.lean").write_text("import Missing\n")
            (b / "Dep.lean").write_text("import Different\n")
            with self.assertRaisesRegex(ValueError, "Ambiguous Lean import Dep"):
                resolve_dependencies(project, ["Main"], [a,b], [pinned])
            with self.assertRaisesRegex(FileNotFoundError, "Main -> Dep -> Missing"):
                resolve_dependencies(project, ["Main"], [a], [pinned])
            (pinned / "Missing.olean").touch()
            self.assertEqual(dependency_order(project, ["Main"], [a], [pinned]), ["Dep","Main"])
            (project / "Dep.lean").write_text("import Main\n")
            with self.assertRaisesRegex(ValueError, "Cyclic"):
                resolve_dependencies(project, ["Main"], [a,b], [pinned])
            (project / "Dep.lean").write_text("")
            self.assertEqual(resolve_dependencies(project, ["Main"], [a,b], [pinned])[1]["Dep"], project / "Dep.lean")
            (pinned / "Dep.olean").touch()
            with self.assertRaisesRegex(ValueError, "shadows pinned"):
                resolve_dependencies(project, ["Main"], [a,b], [pinned])
            with self.assertRaisesRegex(FileNotFoundError, "Missing Lean root"):
                resolve_dependencies(project, ["Absent"], [a,b], [pinned])

    def test_discover_cross_directory_roots_without_draft_search(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            formal = root / "research/nightfall/formalization"
            product = formal / "product_space"
            obs = formal / "observability"
            vendor = formal / "vendor/package"
            draft = root / "research/nightfall/unrelated-draft/project"
            for p in (product, obs, vendor, draft, formal / ".hidden"):
                p.mkdir(parents=True)
            (product / "Bridge.lean").write_text("import ActualSourceQ223802Terminal\n")
            (obs / "ActualSourceQ223802Terminal.lean").write_text("")
            (draft / "ActualSourceQ223802Terminal.lean").write_text("import Wrong\n")
            roots = repository_source_roots(root)
            self.assertEqual(set(roots), {product, obs, vendor})
            order, sources, _, _ = resolve_dependencies(product, ["Bridge"], roots)
            self.assertEqual(order, ["ActualSourceQ223802Terminal", "Bridge"])
            self.assertEqual(sources["ActualSourceQ223802Terminal"], obs / "ActualSourceQ223802Terminal.lean")
            other = formal / "another_canonical_root"
            other.mkdir()
            (other / "ActualSourceQ223802Terminal.lean").write_text("")
            with self.assertRaisesRegex(ValueError, "Ambiguous Lean import"):
                resolve_dependencies(product, ["Bridge"], repository_source_roots(root))

    def test_source_only_receipt_fingerprints_fallback_roots(self):
        unit = dict(U, modules=["Main"])
        paths = e.inputs(unit, e.WORKFLOW)
        self.assertIn("research/nightfall/formalization", paths)
        self.assertNotIn("research/nightfall/formalization", e.inputs(U, e.WORKFLOW))

    def test_direct_manuscript_intake_needs_no_duplicate_manifest(self):
        import json
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = dict(D, coverage_id="example", manuscript_sha256="d"*64)
            contract = dict(doc, schema="nightfall-manuscript-coverage/v1",
                            review_reference="review", obligations=coverage_for([U])["obligations"],
                            replay_units=[U])
            (root / "example.json").write_text(json.dumps(contract))
            self.assertEqual(e.intake_doc("example", root / "absent.json", root), doc)
            with self.assertRaises(ValueError):
                e.intake_doc("../example", root / "absent.json", root)

    def test_retry_transient_http_and_fail_closed_on_missing(self):
        from urllib.error import HTTPError
        temporary = HTTPError("https://example.invalid", 503, "unavailable", {}, None)
        missing = HTTPError("https://example.invalid", 404, "missing", {}, None)
        from unittest.mock import Mock
        operation = Mock(side_effect=[temporary, temporary, "original log"])
        with patch.object(e.time, "sleep") as sleep:
            self.assertEqual(e.retry_transient(operation, e.transient_http), "original log")
            self.assertEqual(sleep.call_count, 2)
        operation = Mock(side_effect=missing)
        with self.assertRaises(HTTPError):
            e.retry_transient(operation, e.transient_http)
        self.assertEqual(operation.call_count, 1)
        failure = subprocess.CalledProcessError(1, "gh", stderr="gh: HTTP 503")
        self.assertTrue(e.transient_cli(failure))
        self.assertFalse(e.transient_cli(subprocess.CalledProcessError(1, "gh", stderr="gh: HTTP 404")))

    def test_proof_search_rewrites_only_explicit_placeholder(self):
        frozen = 'theorem goal (n : Nat) : n + 0 = n := by\n'
        old = frozen + '  -- NIGHTFALL_AUTOPROVE\n  fail "NIGHTFALL_AUTOPROVE"\n'
        candidate, count = repair_marked_proofs(old)
        self.assertEqual(count, 1)
        self.assertTrue(candidate.startswith(frozen))
        self.assertIn("omega", candidate)
        self.assertNotIn("sorry", candidate)
        ordinary = frozen + "  omega\n"
        self.assertEqual(repair_marked_proofs(ordinary), (ordinary, 0))

    def test_typed_manuscript_requires_every_endpoint_in_one_main(self):
        doc = {"coverage_id":"example","manuscript":"Example v1","manuscript_sha256":"d"*64}
        u = dict(U, modules=["Main"], statement_module="Statements",
                 statement_sha256="e"*64, statement_types={"Example.theorem":"Spec.result"})
        contract = dict(doc, schema="nightfall-manuscript-coverage/v1", review_reference="review",
                        obligations=coverage_for([U])["obligations"], replay_units=[u])
        self.assertEqual(e.validate_coverage(contract,doc),contract["obligations"])
        self.assertNotEqual(e.statement_identity(u), e.statement_identity(dict(u,statement_sha256="f"*64)))
        for bad in (dict(u,modules=["A"]),dict(u,statement_types={}),
                    dict(u,statement_module="Main"),dict(u,statement_sha256="invalid")):
            with self.assertRaises(ValueError):
                e.validate_coverage(dict(contract,replay_units=[bad]),doc)
        with self.assertRaises(ValueError):
            e.validate_coverage(dict(contract,replay_units=[dict(U,modules=["Main"])]),doc)
        with self.assertRaises(ValueError):
            e.validate_coverage(dict(contract,obligations=contract["obligations"]+
                [{"id":"missing","location":"Corollary","declarations":["Example.missing"]}]),doc)

    def test_source_only_manifest(self):
        unit = dict(U, modules=["A", "B.Terminal"])
        doc = dict(D, units=[unit])
        self.assertEqual(e.validate(doc), [unit])
        self.assertEqual(e.spec(unit)["modules"], ["A", "B.Terminal"])
        with self.assertRaisesRegex(ValueError, "one source-only manuscript unit"):
            e.validate(dict(D, units=[unit, dict(unit, id="other", directory="research/nightfall/other")]))
        # Existing separate historical run.sh units are still readable.
        self.assertEqual(len(e.validate(dict(D, units=[U, dict(U, id="other")]))), 2)
        self.assertIn("scripts/nightfall_source_replay.py", e.inputs(unit, e.WORKFLOW))
        for bad in ([], ["../A"], ["A", "A"], ["A; bad"]):
            with self.assertRaises(ValueError):
                e.validate(dict(D, units=[dict(unit, modules=bad)]))
        self.assertEqual(e.validate(dict(D, units=[])), [])
        self.assertEqual(e.validate({"schema":D["schema"],"manuscript":"pointer"}), [])

class ParallelReplayTests(unittest.TestCase):
    def test_parallel_diamond_and_dependency_barrier(self):
        from nightfall_source_replay import schedule_modules
        from threading import Barrier, Lock
        edges = {"Core": [], "Left": ["Core"], "Right": ["Core"],
                 "Main": ["Left", "Right", "Mathlib"]}
        done = set()
        lock = Lock()
        barrier = Barrier(2, timeout=5)
        def execute(m):
            with lock:
                self.assertTrue((set(edges[m]) & set(edges)) <= done)
                self.assertNotIn(m, done)
            if m in ("Left", "Right"):
                barrier.wait()  # fails if independent modules execute serially
            with lock:
                done.add(m)
            return m
        self.assertEqual(schedule_modules(list(edges), edges, execute, 2),
                         {m: m for m in edges})
        self.assertEqual(done, set(edges))

    def test_failed_kernel_blocks_terminal_and_fails_closed(self):
        from nightfall_source_replay import schedule_modules
        visited = []
        def execute(m):
            visited.append(m)
            if m == "Broken":
                raise RuntimeError("kernel rejected object")
        with self.assertRaisesRegex(RuntimeError, "kernel rejected"):
            schedule_modules(["Broken", "Terminal"],
                             {"Broken": [], "Terminal": ["Broken"]}, execute, 2)
        self.assertEqual(visited, ["Broken"])

    def test_cycle_and_duplicate_fail_closed(self):
        from nightfall_source_replay import schedule_modules
        with self.assertRaisesRegex(ValueError, "cycle"):
            schedule_modules(["A", "B"], {"A": ["B"], "B": ["A"]}, lambda m: m, 2)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            schedule_modules(["A", "A"], {"A": []}, lambda m: m, 2)

    def test_content_identity_invalidates_exact_reverse_cone(self):
        from nightfall_source_replay import module_fingerprints
        closure = {"A": {"sha256": "a"*64, "imports": ["Mathlib"]},
                   "B": {"sha256": "b"*64, "imports": ["A"]},
                   "C": {"sha256": "c"*64, "imports": []},
                   "Main": {"sha256": "d"*64, "imports": ["B", "C"]}}
        order = list(closure)
        original = module_fingerprints(order, closure, "e"*64)
        updated = copy.deepcopy(closure)
        updated["A"]["sha256"] = "f"*64
        changed = module_fingerprints(order, updated, "e"*64)
        self.assertEqual({m for m in order if changed[m] != original[m]}, {"A", "B", "Main"})
        pinned = module_fingerprints(order, closure, "0"*64)
        self.assertTrue(all(pinned[m] != original[m] for m in order))

    def test_serial_override_and_worker_validation(self):
        from nightfall_source_replay import replay_workers
        with patch.dict(os.environ, {"NIGHTFALL_REPLAY_WORKERS": "1"}):
            self.assertEqual(replay_workers(), 1)
        with patch.dict(os.environ, {"NIGHTFALL_REPLAY_WORKERS": "0"}):
            with self.assertRaises(ValueError):
                replay_workers()

class DistributedReplayTests(unittest.TestCase):
    def test_critical_path_priority(self):
        from nightfall_source_replay import critical_path_ranks, schedule_modules
        edges = {"A": [], "Z": [], "Z1": ["Z"], "Z2": ["Z1"], "Main": ["A", "Z2"]}
        self.assertGreater(critical_path_ranks(list(edges), edges)["Z"],
                           critical_path_ranks(list(edges), edges)["A"])
        order = []
        schedule_modules(list(edges), edges, order.append, 1)
        self.assertEqual(order[0], "Z")
        self.assertEqual(order[-1], "Main")

    def test_partition_is_ancestor_closed_and_distributes_wide_fanout(self):
        from nightfall_source_replay import shard_plan
        edges = {"Base": []}
        edges.update({f"S{i}": ["Base"] for i in range(64)})
        edges["Main"] = [f"S{i}" for i in range(64)]
        modules = list(edges)
        plan = shard_plan(modules, edges, 8)
        self.assertEqual(plan, shard_plan(modules, edges, 8))
        self.assertEqual(len(plan), 8)
        self.assertEqual(set().union(*(set(x) for x in plan)), set(modules) - {"Main"})
        for lane in plan:
            self.assertTrue(5 <= len(lane) <= 12)
            self.assertTrue(all(set(edges[m]) <= set(lane) for m in lane))

    def test_shard_transport_rejects_stale_dependency_and_corruption(self):
        from nightfall_source_replay import object_identity, restore_shard_object
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "shard"
            origin = base / "objects" / "Foo" / "Bar.olean"
            origin.parent.mkdir(parents=True)
            origin.write_bytes(b"proof")
            origin.with_suffix(".olean.private").write_bytes(b"private")
            dest = Path(tmp) / "target" / "Bar.olean"
            dest.parent.mkdir()
            record = {"Foo.Bar": {"source_key": "key", "dependencies": {"Core": "hash"},
                                  "files": object_identity(origin)}}
            candidates = [(base, record)]
            self.assertFalse(restore_shard_object(dest, "Foo.Bar", "stale", {"Core":"hash"}, candidates))
            self.assertFalse(restore_shard_object(dest, "Foo.Bar", "key", {"Core":"wrong"}, candidates))
            self.assertFalse(dest.exists())
            self.assertTrue(restore_shard_object(dest, "Foo.Bar", "key", {"Core":"hash"}, candidates))
            self.assertEqual(object_identity(dest), record["Foo.Bar"]["files"])
            origin.write_bytes(b"tampered")
            with self.assertRaisesRegex(ValueError, "corrupted shard object"):
                restore_shard_object(dest, "Foo.Bar", "key", {"Core":"hash"}, candidates)

    def test_prior_run_trust_boundary(self):
        from nightfall_source_replay import validate_prior_run
        repo = "owner/repo"
        good = {"id": 12, "status": "completed", "conclusion": "success",
                "event": "workflow_dispatch", "path": ".github/workflows/nightfall-certify.yml",
                "head_branch": "main", "head_repository": {"full_name": repo}, "head_sha": "a"*40}
        self.assertEqual(validate_prior_run(good, repo, 12), "a"*40)
        for patch in ({"id": 13}, {"event": "pull_request"}, {"status": "in_progress"},
                      {"conclusion": "failure"}, {"head_repository": {"full_name": "fork/repo"}},
                      {"head_branch": "untrusted"}, {"path": ".github/workflows/other.yml"},
                      {"head_sha": "not-a-commit"}):
            with self.assertRaisesRegex(ValueError, "not an eligible"):
                validate_prior_run(dict(good, **patch), repo, 12)

    def test_cross_commit_reuse_rebuilds_the_current_statement_model(self):
        from nightfall_source_replay import prior_rebuild_modules
        model = {"Definitions": "a"*64, "Statements": "b"*64}
        self.assertEqual(prior_rebuild_modules({"statement_sources": model}, model, "old", "new"), set(model))
        self.assertEqual(prior_rebuild_modules({}, None, "same", "same"), set())
        for unit, actual in (({}, None), ({"statement_sources": model}, {"Statements": "b"*64})):
            with self.assertRaisesRegex(ValueError, "frozen typed statement model"):
                prior_rebuild_modules(unit, actual, "old", "new")

    def test_prior_artifact_authentication_round_trip_and_digest_attack(self):
        import base64
        import hashlib
        import io
        import json
        import zipfile
        from nightfall_source_replay import REUSE_ENGINE_FILES, trusted_prior_objects
        repo, commit, run_id = "owner/repo", "a"*40, 12
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            root.mkdir()
            for name in REUSE_ENGINE_FILES:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(name)
            data = io.BytesIO()
            record = {"Foo": {"status": "fresh-compile-and-kernel-pass",
                              "source_key": "key", "dependencies": {},
                              "files": {"Foo.olean": hashlib.sha256(b"proof").hexdigest()}}}
            with zipfile.ZipFile(data, "w") as z:
                z.writestr("objects.json", json.dumps({"run_id": str(run_id), "commit": commit, "records": record}))
                z.writestr("objects/Foo.olean", b"proof")
            archive = data.getvalue()
            artifact = {"id": 99, "name": "nightfall-reusable-objects", "expired": False,
                        "digest": "sha256:" + hashlib.sha256(archive).hexdigest(),
                        "workflow_run": {"id": run_id, "head_sha": commit}}
            run = {"id": run_id, "status": "completed", "conclusion": "success", "event": "workflow_dispatch",
                   "path": ".github/workflows/nightfall-certify.yml", "head_branch": "main",
                   "head_repository": {"full_name": repo}, "head_sha": commit}
            prefix = "/repos/" + repo
            def get(cmd):
                path = cmd[-1]
                if path == prefix + "/actions/runs/" + str(run_id):
                    value = run
                elif "/artifacts?" in path:
                    value = {"artifacts": [artifact]}
                else:
                    name = path.split("/contents/", 1)[1].split("?", 1)[0]
                    value = {"encoding": "base64", "content": base64.b64encode((root / name).read_bytes()).decode()}
                return json.dumps(value).encode()
            def download(cmd, stdout, check):
                self.assertTrue(check)
                self.assertTrue(cmd[-1].endswith("/artifacts/99/zip"))
                stdout.write(archive)
            with patch.dict(os.environ, {"GITHUB_REPOSITORY": repo, "GITHUB_RUN_ID": "13"}), \
                 patch("nightfall_source_replay.subprocess.check_output", side_effect=get), \
                 patch("nightfall_source_replay.subprocess.run", side_effect=download):
                destination = Path(tmp) / "good"
                records, provenance = trusted_prior_objects(root, destination, run_id)
                self.assertEqual(records, record)
                self.assertEqual(provenance["artifact_id"], 99)
                self.assertEqual((destination / "objects/Foo.olean").read_bytes(), b"proof")
                artifact["digest"] = "sha256:" + "0"*64
                with self.assertRaisesRegex(ValueError, "digest mismatch"):
                    trusted_prior_objects(root, Path(tmp) / "bad", run_id)

if __name__ == "__main__":
    unittest.main()
