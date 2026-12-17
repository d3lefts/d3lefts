"""Replay the exact 1a seventh affine split after the pinned stage6 lineage."""
import array
import gzip
import os
import hashlib
import json
import subprocess
import sys
import tempfile
import urllib.request
from fractions import Fraction as F
from pathlib import Path

P=Path(__file__).resolve().parent
R=json.loads((P/"RESULTS.json").read_text())
URL="https://raw.githubusercontent.com/math-optimization-problems/c1a-sidon-autocorrelation/6e48666980fb0fd65c8fb5dd04ba21a119f833e5/upper-bound-exact/certificate/witness_c1a_N8388608.i64le.gz"
dig=lambda x: hashlib.sha256(x).hexdigest()
def run(*args, **kwargs):
    return subprocess.check_output([str(a) for a in args], **kwargs)
assert sys.byteorder=="little"
with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    run("cc","-O3",P/"refine_affine.c","-o",t/"split")
    run("cc","-O3","-fopenmp",P/"ntt_parallel.c","-lz","-o",t/"ntt")
    if os.environ.get("GMP_RECHECK")=="1":
        run("cc","-O3",P/"score_cs.c","-lgmp","-o",t/"score")
    if len(sys.argv)>1 and sys.argv[1]=="--stage4":
        src=Path(sys.argv[2]).resolve()
    else:
        raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=120).read()
        assert dig(raw)==R["upstream_gzip_sha256"]
        raw=gzip.decompress(raw)
        assert dig(raw)==R["upstream_raw_sha256"]
        (t/"raw").write_bytes(raw)
        run(sys.executable,P/"apply.py",t/"raw",P/"patch.json",t/"parent")
        raw=(t/"parent").read_bytes()
        assert dig(raw)==R["retarget_start_sha256"]
        h=array.array("Q"); h.frombytes(raw); del raw
        coarse=array.array("Q",(sum(h[i:i+32]) for i in range(0,len(h),32))); del h
        src=t/"coarse"; src.write_bytes(coarse.tobytes()); del coarse
        for i,row in enumerate(R["stages"],1):
            dst=t/f"ours{i}"
            run(t/"split",src,dst,row["a_numerator"],row["b_numerator"],R["split_denominator"])
            assert dig(dst.read_bytes())==row["raw_sha256"]
            src=dst
    assert dig(src.read_bytes())=="747ea4fe9cc15b5f949c17930d1b74408a2e1fdfb4b90dea41282f321961322d"
    for i,a,b,hsh in (
        (5,30758060705,56351958250,"f0a5279ca17365412c04bac315f98e400febefc6905d50befdc1c2c5f59e2a0c"),
        (6,22423886703,41773144045,"9f4c91d712bcc20ee9a5165305454f1ca8e104fe729934dd16b842e5f562fe4f")):
        dst=t/f"stage{i}"
        run(t/"split",src,dst,a,b,10**17)
        assert dig(dst.read_bytes())==hsh
        src=dst
    old=F(50760535562227597612794955707808320823296,33780349328675905325007335513737584369001)

    wanted=json.loads((P/"stage7.json").read_text())
    dst=t/"stage7"
    run(t/"split",src,dst,wanted["a"],wanted["b"],10**17)
    with dst.open("rb") as fh:
        assert hashlib.file_digest(fh,"sha256").hexdigest()==wanted["sha256"]
    import re
    fields=re.fullmatch(r"N=(\d+) S=(\d+) M=(\d+) k=(\d+) ties=(\d+)",wanted["receipt"])
    N,S,M,k,ties=map(int,fields.groups())
    env=dict(os.environ)
    env.setdefault("OMP_NUM_THREADS","2")
    doc=json.loads(run(t/"ntt","--mode","c1a","--format","i64le_raw",dst,text=True,env=env))
    assert doc["direct_lag_verified"]
    assert (doc["N"],int(doc["abs_sum_S"]),int(doc["max_abs_ck"]),doc["deciding_lag"])==(N,S,M,k)
    print("NTT/CRT: ",doc)
    if os.environ.get("GMP_RECHECK")=="1":
        receipt=run(t/"score",dst,text=True).strip()
        assert receipt==wanted["receipt"]
        print("GMP:",receipt)
    assert N==33554432 and S==47051344014853647232256
    endpoint=F(2*N*M,S*S)
    assert endpoint==F(wanted["exact"]) and endpoint<old
    shown=F(wanted["advertised"])
    assert endpoint<=shown<old
    print("Exact improved upper endpoint:",endpoint,"<=",shown)
