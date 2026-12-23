import json
from pathlib import Path
import tempfile
import unittest
import zipfile
from fractions import Fraction

from frontieror_lab.lab import bundle, initialize, run_case
from frontieror_lab.scoring import instance_score, round_score

# Synthetic diagnostic only, not a contest problem or candidate.
SOLVER = """
import argparse,json
p=argparse.ArgumentParser()
for a in ('problem','instance','output','time-limit'): p.add_argument('--'+a)
a=p.parse_args()
x=json.load(open(a.instance))['x']
json.dump({'objective_value':x*x,'decision':x},open(a.output,'w'))
"""
CHECKER = """
import argparse,json
p=argparse.ArgumentParser()
for a in ('instance','solution','output'): p.add_argument('--'+a)
a=p.parse_args()
i=json.load(open(a.instance))
s=json.load(open(a.solution))
d=s['decision']
cost=sum(d for _ in range(d))
ok=d==i['x'] and s['objective_value']==cost
json.dump({'accepted':ok,'objective_value':cost,'reason':'synthetic check'},open(a.output,'w'))
"""

class Scoring(unittest.TestCase):
    def test_same_signs(self):
        for sense, z, r, wanted in [
            ("min", 4, 6, Fraction(3,2)), ("max", 4, 6, Fraction(2,3)),
            ("min", -4, -6, Fraction(2,3)), ("max", -4, -6, Fraction(3,2)),
            ("min", 1, 9, 2), ("max", -1, -9, 2),
        ]:
            with self.subTest(sense=sense,z=z,r=r):
                self.assertEqual(instance_score(z,r,sense,accepted=True),wanted)
    def test_cross_sign_zero(self):
        for sense,z,r,wanted in [
            ("min",0,1,2),("min",1,0,0),("max",0,-1,2),("max",0,1,0),
            ("max",5,-5,2),("min",5,-5,0),("min",0,0,1),("max",0,0,1)
        ]:
            self.assertEqual(instance_score(z,r,sense,accepted=True),wanted)
    def test_rejection(self):
        self.assertEqual(instance_score(None,None,"min",accepted=False),0)
    def test_nonfinite(self):
        with self.assertRaises(ValueError):
            instance_score("NaN",1,"min",accepted=True)
    def test_round_missing_and_equal_weight(self):
        self.assertEqual(round_score(["a","b","c"],{"a":[1,1,1],"b":[2]}),1)
    def test_round_invalid(self):
        for ids,scores in [(["a","a"],{}),(["a"],{"b":[1]}),(["a"],{"a":[]}),(["a"],{"a":[3]})]:
            with self.assertRaises(ValueError):
                round_score(ids,scores)

class Workspace(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root=initialize(Path(self.temp.name)/"local")
        self.alg=self.root/"algorithms"/"toy"
        self.alg.mkdir()
        (self.alg/"solve.py").write_text(SOLVER)
        self.instance=self.root/"data"/"toy.json"
        self.instance.write_text('{"x":7}')
        self.checker=self.root/"checkers"/"check.py"
        self.checker.write_text(CHECKER)

    def run_fixture(self, trusted=True):
        return run_case(slug="toy",algorithm=self.alg,instance=self.instance,
                        checker=self.checker,seconds=10,receipt_dir=self.root/"runs"/"case",
                        trusted=trusted)

    def test_init_idempotent(self):
        initialize(self.root)
        self.assertTrue(self.instance.exists())
    def test_local_accept(self):
        r=self.run_fixture()
        self.assertTrue(r["accepted"])
        self.assertEqual(r["recomputed_objective"],"49")
        self.assertEqual(len(r["solution_sha256"]),64)
        self.assertEqual(json.loads((self.root/"runs"/"case"/"receipt.json").read_text()),r)
    def test_reject_wrong_objective(self):
        (self.alg/"solve.py").write_text(SOLVER.replace("x*x","x*x+1"))
        self.assertFalse(self.run_fixture()["accepted"])
    def test_reject_missing_output(self):
        (self.alg/"solve.py").write_text("pass")
        self.assertEqual(self.run_fixture()["status"],"invalid")
    def test_reject_nonfinite(self):
        (self.alg/"solve.py").write_text(SOLVER.replace("x*x","float('nan')"))
        self.assertEqual(self.run_fixture()["status"],"invalid")
    def test_reject_crash(self):
        (self.alg/"solve.py").write_text("raise RuntimeError('boom')")
        self.assertEqual(self.run_fixture()["status"],"crash")
    def test_reject_untrusted(self):
        with self.assertRaises(ValueError):
            self.run_fixture(False)
    def test_reject_bad_checker(self):
        self.checker.write_text("raise RuntimeError('bad checker')")
        self.assertFalse(self.run_fixture()["accepted"])
    def test_deterministic_bundle(self):
        (self.alg/".env").write_text("do not package")
        manifest={"toy":["solve.py"]}
        a=self.root/"exports"/"a.zip"
        b=self.root/"exports"/"b.zip"
        x=bundle(algorithm_root=self.alg.parent,manifest=manifest,output=a)
        y=bundle(algorithm_root=self.alg.parent,manifest=manifest,output=b)
        self.assertEqual(x,y)
        with zipfile.ZipFile(a) as z:
            self.assertEqual(z.namelist(),["toy/solve.py"])
    def test_bundle_bad_paths(self):
        for name in ("../data/toy.json",".env","/tmp/secret.txt","a\\b.py"):
            with self.assertRaises(ValueError):
                bundle(algorithm_root=self.alg.parent,manifest={"toy":["solve.py",name]},
                       output=self.root/"exports"/"x.zip")
    def test_bundle_missing_entrypoint(self):
        with self.assertRaises(ValueError):
            bundle(algorithm_root=self.alg.parent,manifest={"toy":[]},
                   output=self.root/"exports"/"x.zip")
    def test_bundle_link(self):
        (self.alg/"other.py").symlink_to(self.checker)
        with self.assertRaises(ValueError):
            bundle(algorithm_root=self.alg.parent,manifest={"toy":["solve.py","other.py"]},
                   output=self.root/"exports"/"x.zip")

if __name__ == "__main__":
    unittest.main()
