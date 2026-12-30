# Independent local RH cone replay

Exact input: DXRG `RH-solution.ndjson.zst`, 215,017,749 bytes,
SHA256 d32161ec0aa7e4d6b500f515a3621d4ffd93ef752bb74da95a4e4446cb006ed0,
decompressed to 1,297,708,267 bytes and 23,794,773 records.
Export declares Lean 4.34.1.

Checker: official con-ron bundled with Lean 4.36.0, executable
SHA256 4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef.
Primary invocation: `con-ron --verified --jobs=4 --progress=10000 RH-solution.ndjson`.
The first single-worker attempt timed out without a verdict. The
four-worker retry completed in 479.913 seconds of checker time,
exit 0. Accepted 109,501 declarations; 107,870/107,870 pending checks
completed, with a small in-process model expansion reported by the
checker. Our local count differs from the 109,505
declarations cited by DXRG; we have not reconciled the count conventions. Retain the exact local output rather than
relabeling our count.

Exact raw log: rh-con-ron-verified.log
SHA256 0d6f92d9310d14b60e1493c076bd8967b64f50de3231105b7f0befe065ac2071.

The root was independently decoded as GaussianFoundations.Main.riemann
and its type the zero-argument root constant RiemannHypothesis.
All 18 unique proof-value dependency edges leading to the strengthened
NIGHTFALL endpoints were independently checked against 973 exact
expression IDs (separate certifier). This confirms the isolated
artifact and proof dependency, not independent human review of
every proof or original claim to the RH proof.
