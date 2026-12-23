# NIGHTFALL 70a · review package

**Proposed bound: \(C_{70}<1.93\).** This lowers the endpoint by more than
0.1422 (6.86%) from the 2.0722 candidate in PR #771. The unrounded bound
expression is \(\sqrt{17/8}\exp(31/100-1/34)\).

- PROOF.md: weighted convex lifts, the explicit fixed transport test, and prior work.
- verify.py: exact-rational quadratic, endpoint and beta-moment checks.
- check_alt.py: separate rational endpoint check using a different exponential bound and square completion.
- replay.txt: output reproduced from clean archive extraction.
- SHA256SUMS: hashes of the proof and replay sources.

Run SHA256SUMS using sha256sum -c, then run each script with python3 -I -B -O. Standard library only.

For Work: PRs #688 and #771 already address the same cell. Preserve both contributors' provenance and coordinate consolidation after personal review. Do not treat the optional 1.743 comparison as independent of Du's input.


Submission erratum (18 December): in Section 3, with x=(rs)^(-1/2), the coefficient starts with x^2, and the AM–GM and log divided-difference bounds use x+2, not x^2+2. The corrected displayed inequality is (x+2)^2. This is a notation correction; the transport integral and final constant are unchanged. The original proof is preserved as PROOF.original.md. Both arithmetic checks were rerun on the revised package.
