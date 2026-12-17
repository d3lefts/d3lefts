#!/usr/bin/env python3
import base64
import copy
import hashlib
import io
import json
import unittest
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
    def test_read_index_uses_raw_pinned_blob_and_write_preserves_cas(self):
        raw=json.dumps(fresh()).encode()
        sha=hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
        api=m.API("d3lefts/d3lefts","test-token")
        entry={"type":"file","sha":sha,"size":len(raw),"encoding":"none"}
        with patch.object(api.opener,"open",side_effect=[
            io.BytesIO(json.dumps(entry).encode()),io.BytesIO(raw),io.BytesIO(b"{}")]) as req:
            data,old_sha=m.read_index(api)
            self.assertEqual(data,fresh())
            self.assertEqual(old_sha,sha)
            m.write_index(api,raw,old_sha)
        meta,blob,write=[c.args[0] for c in req.call_args_list]
        self.assertTrue(meta.full_url.endswith("/contents/"+m.DATA_FILE+"?ref="+m.DATA_BRANCH))
        self.assertTrue(blob.full_url.endswith("/git/blobs/"+sha))
        self.assertEqual(blob.get_header("Accept"),"application/vnd.github.raw+json")
        self.assertEqual(write.get_method(),"PUT")
        body=json.loads(write.data)
        self.assertEqual((body["branch"],body["sha"]),(m.DATA_BRANCH,sha))
        self.assertEqual(base64.b64decode(body["content"]),raw)

    def test_index_rejects_corrupt_truncated_and_oversized_blobs(self):
        raw=json.dumps(fresh()).encode()
        sha=hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
        entry={"type":"file","sha":sha,"size":len(raw)}
        api=m.API("d3lefts/d3lefts","test-token")
        for returned,msg in [(b" "*len(raw),"blob mismatch"),(raw[:-1],"size mismatch"),
                             (raw+b"x","oversized response")]:
            with self.subTest(msg=msg),patch.object(api.opener,"open",side_effect=[
                io.BytesIO(json.dumps(entry).encode()),io.BytesIO(returned)]):
                with self.assertRaisesRegex(ValueError,msg):m.read_index(api)
        with patch.object(m,"INDEX_MAX_BYTES",len(raw)-1),patch.object(
            api.opener,"open",return_value=io.BytesIO(json.dumps(entry).encode())) as req:
            with self.assertRaisesRegex(ValueError,"invalid receipt index size"):m.read_index(api)
            with self.assertRaisesRegex(ValueError,"updated receipt index exceeds"):m.write_index(api,raw,sha)
            self.assertEqual(req.call_count,1)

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
