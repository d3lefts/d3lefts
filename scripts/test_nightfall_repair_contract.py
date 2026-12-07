import copy
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from nightfall_endpoint_plan import select, select_with_context
from nightfall_repair_contract import snapshot, verify_repair
from nightfall_source_replay import require_committed_bytes, verify_statement_sources
from test_nightfall_endpoint_plan import contract


class RepairAndReceiptTests(unittest.TestCase):
    def test_equivalent_repair_preserves_obligations(self):
        before = contract()
        after = copy.deepcopy(before)
        after["endpoint_modules"]["Example.one"] = "RepairedProof"
        after["archived_receipts"] = [{"reference": "original immutable read"}]
        after["obligations"].reverse()
        self.assertEqual(len(verify_repair(snapshot(before, b"pin"),
                                           snapshot(after, b"pin"))), 64)

    def test_changed_reviewed_boundary_fails_closed(self):
        before = contract()
        for mutate in (
            lambda c: c.update(manuscript_sha256="f" * 64),
            lambda c: c["obligations"][0].update(location="other section"),
            lambda c: c["replay_units"][0]["statement_types"].update({"Example.one": "Spec.Weaker"}),
            lambda c: c["replay_units"][0].update(statement_sha256="f" * 64),
            lambda c: (c["obligations"].pop(), c["replay_units"][0]["declarations"].pop(),
                       c["replay_units"][0]["statement_types"].pop("Example.two")),
        ):
            after = copy.deepcopy(before)
            mutate(after)
            with self.assertRaisesRegex(ValueError, "reviewed boundary"):
                verify_repair(snapshot(before, b"pin"), snapshot(after, b"pin"))
        with self.assertRaisesRegex(ValueError, "compiler_lock_sha256"):
            verify_repair(snapshot(before, b"pin"), snapshot(before, b"new pin"))

    def test_imported_model_cannot_drift_under_unchanged_statement(self):
        unit = contract()["replay_units"][0]
        bytes_by_module = {"Statements": b"import Model", "Model": b"def model := 1",
                           "Proof": b"old proof"}
        edges = {"Statements": ["Model"], "Model": ["Mathlib"], "Proof": ["Statements"]}
        unit["statement_sha256"] = hashlib.sha256(bytes_by_module["Statements"]).hexdigest()
        unit["statement_sources"] = verify_statement_sources(unit, bytes_by_module, edges)
        self.assertEqual(set(unit["statement_sources"]), {"Statements", "Model"})
        bytes_by_module["Proof"] = b"new proof"
        verify_statement_sources(unit, bytes_by_module, edges)
        bytes_by_module["Model"] = b"def model := 2"
        with self.assertRaisesRegex(ValueError, "imports changed: Model"):
            verify_statement_sources(unit, bytes_by_module, edges)

    def test_source_bytes_at_advertised_commit(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            def git(*args):
                return subprocess.check_output(["git", "-C", d, *args], stderr=subprocess.DEVNULL)
            git("init", "-q")
            (root / "A.lean").write_bytes(b"theorem a : True := trivial\n")
            (root / "Alias.lean").symlink_to("A.lean")
            git("add", "A.lean", "Alias.lean")
            git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "fixture")
            sha = git("rev-parse", "HEAD").decode().strip()
            source = (root / "A.lean").read_bytes()
            require_committed_bytes(root, sha, {"A.lean": source})
            for label, candidate, error in (("A.lean", b"dirty", "differs"),
                ("Untracked.lean", source, "not a committed regular file"),
                ("Alias.lean", source, "not a committed regular file")):
                with self.assertRaisesRegex(ValueError, error):
                    require_committed_bytes(root, sha, {label: candidate})

    def test_typed_scope_keeps_focused_and_full_distinct(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / ".nightfall").mkdir()
            (root / ".nightfall/certify.json").write_text('{"inventory":"inventory.json"}')
            (root / "docs").mkdir()
            (root / "docs/lean-compiler-lock.json").write_bytes(b"pin")
            (root / "research/nightfall/example/project").mkdir(parents=True)
            raw = json.dumps(contract()).encode()
            (root / "inventory.json").write_bytes(raw)
            full = select_with_context(root)
            focused = select_with_context(root, requested_inventory="inventory.json", requested_ids="one")
            self.assertEqual(select(root), full[:3])
            self.assertEqual(full[3]["obligations"], ["one", "two"])
            self.assertEqual(focused[3]["obligations"], ["one"])
            self.assertEqual(full[3]["manuscript_boundary"], focused[3]["manuscript_boundary"])
            self.assertEqual(full[3]["manifest_sha256"], hashlib.sha256(raw).hexdigest())
            self.assertEqual(focused[2], "focused")

    def test_large_unit_never_enters_a_github_output_or_environment_variable(self):
        script = Path(__file__).with_name("nightfall_endpoint_plan.py").resolve()
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / ".nightfall").mkdir()
            (root / ".nightfall/certify.json").write_text('{"unit":"unit.json"}')
            (root / "research/nightfall/example/project").mkdir(parents=True)
            names = ["Proof.endpoint_name_which_is_deliberately_long_" + str(i) for i in range(3800)]
            unit = {"id":"large", "directory":"research/nightfall/example", "modules":["Main"],
                    "declarations":names}
            (root / "unit.json").write_text(json.dumps(unit))
            env = dict(os.environ, GITHUB_OUTPUT=str(root / "outputs"))
            for k in ("EXPECTED_SELECTION_SHA256", "REQUESTED_UNIT", "REQUESTED_INVENTORY",
                      "REQUESTED_IDS", "REQUESTED_MODE"):
                env.pop(k, None)
            cmd = [sys.executable, str(script), "--workflow-selection", "selected.json"]
            subprocess.run(cmd, check=True, cwd=root, env=env, capture_output=True)
            selected = (root / "selected.json").read_bytes()
            self.assertGreater(len(selected), 128 * 1024)
            self.assertLess((root / "outputs").stat().st_size, 200)
            env["EXPECTED_SELECTION_SHA256"] = hashlib.sha256(selected).hexdigest()
            subprocess.run(cmd, check=True, cwd=root, env=env, capture_output=True)
            env["REQUESTED_MODE"] = "diagnostics"
            drift = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True)
            self.assertNotEqual(drift.returncode, 0)
            self.assertIn("differs from diagnostic selection", drift.stderr)


if __name__ == "__main__":
    unittest.main()
