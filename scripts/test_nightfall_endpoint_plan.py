import copy
import json
import tempfile
import unittest
from pathlib import Path

from nightfall_dev_cache import module_key, restore, store
from nightfall_endpoint_plan import focused_unit, backlog

def contract():
    names = ["Example.one", "Example.two"]
    return {"schema": "nightfall-manuscript-coverage/v1", "coverage_id": "example",
            "manuscript": "Example", "manuscript_sha256": "d"*64, "review_reference": "review",
            "obligations": [{"id": x, "location": x, "declarations": [n]}
                            for x,n in zip(["one","two"], names)],
            "endpoint_modules": dict(zip(names, ["ProofOne", "ProofTwo"])),
            "replay_units": [{"id":"example","directory":"research/nightfall/example",
                              "modules":["Main"],"declarations":names,
                              "statement_module":"Statements","statement_sha256":"e"*64,
                              "statement_types":dict(zip(names, ["Spec.one","Spec.two"]))}]}

class Tests(unittest.TestCase):
    def test_focus(self):
        c = contract()
        u = focused_unit(c, ["one"])
        self.assertEqual(u["modules"], ["ProofOne","Statements"])
        self.assertEqual(u["declarations"], ["Example.one"])
        self.assertEqual(u["statement_types"], {"Example.one":"Spec.one"})
        self.assertEqual(u["statement_sha256"], "e"*64)
        self.assertEqual(focused_unit(c, []), c["replay_units"][0])
        for ids in (["one","one"],["missing"]):
            with self.assertRaises(ValueError):
                focused_unit(c, ids)
        c["endpoint_modules"]["Example.one"] = "Main"
        with self.assertRaises(ValueError):
            focused_unit(c, ["one"])
        del c["endpoint_modules"]["Example.one"]
        with self.assertRaises(ValueError):
            focused_unit(c, ["one"])

    def test_backlog(self):
        rows = [{"id":"a","state":"open","depends_on":[]},
                {"id":"b","state":"open","depends_on":["a"]},
                {"id":"c","state":"reported-match","depends_on":[]}]
        doc = {"schema":"nightfall-endpoint-intake/v1","manuscript":"example","source":"test","obligations":rows}
        b = backlog(doc)
        self.assertEqual(b["reported_matches"], 1)
        self.assertEqual([r["id"] for r in b["ready"]], ["a"])
        self.assertEqual(b["ready"][0]["downstream_open"], ["b"])
        rows[0]["depends_on"] = ["b"]
        with self.assertRaises(ValueError):
            backlog(doc)

    def test_cache_key_and_objects(self):
        k = module_key("pin", "X", b"source", {"Y":"old"})
        for key in (module_key("pin2","X",b"source",{"Y":"old"}),
                    module_key("pin","Y",b"source",{"Y":"old"}),
                    module_key("pin","X",b"new",{"Y":"old"}),
                    module_key("pin","X",b"source",{"Y":"new"})):
            self.assertNotEqual(k, key)
        with tempfile.TemporaryDirectory() as t:
            root = Path(t)
            out = root/"obj"/"X.olean"
            out.parent.mkdir()
            out.write_bytes(b"object")
            out.with_suffix(".olean.private").write_bytes(b"private")
            store(root/"cache", k, out)
            target = root/"other"/"X.olean"
            self.assertTrue(restore(root/"cache", k, target))
            self.assertEqual(target.read_bytes(), b"object")
            self.assertEqual(target.with_suffix(".olean.private").read_bytes(), b"private")
            (root/"cache"/k/"X.olean").write_bytes(b"corrupt")
            self.assertFalse(restore(root/"cache", k, root/"fresh"/"X.olean"))
            self.assertFalse((root/"fresh"/"X.olean").exists())

if __name__ == "__main__":
    unittest.main()
