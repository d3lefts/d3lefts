#!/usr/bin/env python3
import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import sync_proof_receipts as m

H="a"*40
B="b"*40
RUN={"id":12,"head_sha":H,"head_repository":{"full_name":"d3lefts/d3lefts"},"status":"completed","name":"NIGHTFALL Lean kernel","path":".github/workflows/nightfall-demo.yml","run_attempt":1}
JOB={"id":25,"conclusion":"success","steps":[{"name":"Audit actual theorem signatures and standard axioms","conclusion":"success"}]}
LOG="[command]/usr/bin/git log -1 --format=%H\n"+H+"\n'Nightfall.Demo.ok' depends on axioms: [propext,\n Classical.choice]\n"
SOURCE="namespace Nightfall.Demo\n/- theorem fake : True := trivial -/\ntheorem ok : True := trivial\nend Nightfall.Demo\n"
def fresh():return {"schema":m.SCHEMA,"records":[],"scanned_jobs":[],"unresolved":[]}
class Fake:
    repo="d3lefts/d3lefts"
    def __init__(self,job=JOB,log=LOG):self.job=job;self.log=log
    def pages(self,*args):return iter([self.job])
    def request(self,*args,**kw):return self.log

class Test(unittest.TestCase):
    def make_seed(self,directory,payload):
        remote=Path(directory)/"remote.git"
        staged=Path(directory)/"seed"
        subprocess.run(["git","init","--bare","--quiet",str(remote)],check=True)
        subprocess.run(["git","init","--quiet","-b",m.DATA_BRANCH,str(staged)],check=True)
        (staged/m.DATA_FILE).write_bytes(m.json_bytes(payload))
        def git(*args):return subprocess.run(["git","-C",str(staged),"-c","user.name=Test","-c","user.email=test@example.com",*args],check=True,stdout=subprocess.PIPE).stdout
        git("add",m.DATA_FILE)
        git("commit","-qm","seed")
        git("push","--quiet",str(remote),m.DATA_BRANCH)
        return remote

    def test_migration_append_digest_state_and_concurrent_push(self):
        with patch.object(m,"ensure_commit"),patch.object(m,"locate",return_value={"Nightfall.Demo.ok":("research/demo.lean",B,3)}):
            data=fresh();m.ingest(Fake(),data,[RUN],10)
        data["last_scan"]={"utc":"2026-12-17T00:00:00+00:00"}
        data["policy"]="preserve me"; data["unresolved"]=[{"job":777,"reason":"old state"}]
        with tempfile.TemporaryDirectory() as directory:
            remote=self.make_seed(directory,data)
            def open_store():
                root=tempfile.TemporaryDirectory(dir=directory)
                self.addCleanup(root.cleanup)
                return m.DataStore(root.name,str(remote))
            first=open_store()
            self.assertIsNone(first.prior)
            self.assertEqual(first.load(),data)
            first_head=first.publish(data)
            x=open_store(); y=open_store()
            self.assertEqual(x.head,first_head)
            self.assertEqual(x.load(),data);y.load()
            old_batch=x.prior["shards"]["records"][0]
            new=copy.deepcopy(data);new["records"].append({**data["records"][0],"run":33,"job":44})
            new["scanned_jobs"].append(44); new["unresolved"]=[]
            second=x.publish(new)
            with self.assertRaises(subprocess.CalledProcessError):y.publish(data)
            reloaded=open_store()
            self.assertEqual(reloaded.head,second);self.assertEqual(reloaded.load(),new)
            self.assertEqual(reloaded.prior["shards"]["records"][0],old_batch)
            self.assertFalse(reloaded.g("ls-tree",second,"--",x.prior["shards"]["unresolved"][0]["path"]))
            historical=reloaded.read(m.DATA_FILE,m.INDEX_MAX_BYTES)
            self.assertEqual(json.loads(historical),data)
            changed=copy.deepcopy(new)
            changed["records"][0]["workflow"]="invalid rewrite"
            with self.assertRaisesRegex(ValueError,"rewrite"):reloaded.publish(changed)
            tampered=bytearray(reloaded.read(old_batch["path"],m.CHUNK_LIMIT));tampered[-2]^=1
            actual_read=reloaded.read
            def read_mutation(path,cap):return bytes(tampered) if path==old_batch["path"] else actual_read(path,cap)
            with patch.object(reloaded,"read",side_effect=read_mutation):
                with self.assertRaisesRegex(ValueError,"digest mismatch"):reloaded.load()

    def test_bounded_chunks_and_invalid_paths(self):
        with patch.object(m,"CHUNK_LIMIT",16):
            groups=list(m.chunks("records",["abcd","efgh","ijkl"]))
            self.assertEqual([n for _,n in groups],[2,1])
            self.assertTrue(all(len(raw)<=16 for raw,_ in groups))
            self.assertEqual([x for raw,_ in groups for x in json.loads(raw)],["abcd","efgh","ijkl"])
            with self.assertRaisesRegex(ValueError,"row exceeds"):list(m.chunks("records",["x"*25]))
        raw,n=next(m.chunks("scanned_jobs",[1,2]))
        ref=m.chunk_descriptor("scanned_jobs",raw,n)
        self.assertRegex(ref["path"],r"^proof-receipt-state/scanned_jobs-[0-9a-f]{64}\.json$")
        with self.assertRaisesRegex(ValueError,"path mismatch"):m.validate_descriptor("scanned_jobs",{**ref,"path":"../elsewhere"})

    def test_output(self):
        self.assertEqual(m.reports(LOG),{"Nightfall.Demo.ok":["Classical.choice","propext"]})
        self.assertEqual(m.checkout(LOG),H)
        self.assertEqual(m.source_decls(SOURCE),[("Nightfall.Demo.ok",3)])
        self.assertEqual(m.reports("\x1b[36;1m'Fake' does not depend on any axioms\x1b[0m"),{})
        self.assertEqual(m.reports("'Bad' depends on axioms: [sorryAx]"),{})
        self.assertEqual(m.reports("'Bad' does not depend on any axioms\n'Bad' depends on axioms: [sorryAx]"),{})
        self.assertEqual(m.checkout(LOG+LOG.replace(H,"c"*40)),None)
        self.assertEqual(m.reports("receipt.json Nightfall.X ACCEPT_STANDARD_AXIOMS ['propext']"),{"Nightfall.X":["propext"]})
    def test_archive_requires_digest_and_interval(self):
        run={"id":12,"head_sha":H}
        job={"started_at":"2026-11-30T01:00:00Z","completed_at":"2026-11-30T02:00:00Z"}
        a={"id":4,"workflow_run":{"id":12,"head_sha":H},"created_at":"2026-11-30T01:30:00Z","digest":"sha256:"+"0"*64}
        with self.assertRaises(ValueError):m.read_archive(Fake(log=b"untrusted bytes"),a,run,job)
        with self.assertRaises(ValueError):m.read_archive(Fake(),{**a,"created_at":"2026-11-29T01:30:00Z"},run,job)
    def test_ingestion(self):
        d=fresh()
        with patch.object(m,"ensure_commit"),patch.object(m,"locate",return_value={"Nightfall.Demo.ok":("research/demo.lean",B,3)}):
            self.assertEqual(m.ingest(Fake(),d,[RUN],10)["added"],1)
            self.assertEqual(m.ingest(Fake(),d,[RUN],10)["added"],0)
        self.assertEqual(len(d["records"]),1)
        bad=copy.deepcopy(d);bad["records"].append(bad["records"][0])
        with self.assertRaises(ValueError):m.validate(bad)
        bad=copy.deepcopy(d);bad["records"][0]["axioms"]=["sorryAx"]
        with self.assertRaises(ValueError):m.validate(bad)
    def test_failed_or_unresolved(self):
        for job in [{**JOB,"conclusion":"failure"},{**JOB,"steps":[]}]:
            self.assertEqual(m.ingest(Fake(job),fresh(),[RUN],10)["jobs_read"],0)
        d=fresh()
        with patch.object(m,"ensure_commit"),patch.object(m,"locate",return_value={}):
            m.ingest(Fake(),d,[RUN],10)
        self.assertEqual(d["records"],[]);self.assertEqual(d["scanned_jobs"],[])
        self.assertEqual(len(d["unresolved"]),1)
    def test_checkout_not_bound(self):
        d=fresh()
        with patch.object(m,"ensure_commit") as ensure:
            m.ingest(Fake(log="'Nightfall.Demo.ok' does not depend on any axioms"),d,[RUN],10)
            ensure.assert_not_called()
        self.assertEqual(d["records"],[])
if __name__=="__main__":unittest.main()
