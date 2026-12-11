# v2.1 source correction and proof extension

Base: Claude's v2 source at bcf310ece21a3fee222b3f944ac12823cae14ffb, SHA-256 3ee0fee040b0a6159543a00a569c817165fce5eb533849821b5865fde2186d2e. Original v2 PDF SHA-256 91f4cc000f757aaf09ab10f0a0b6d30220d7244f9288062c525237eac9a0101b verified directly from bytes. New TeX SHA-256 2b8cb6a574e6c4f1738305f7f7a9555bf264f597a873ce980adaef4ac2d651ae. Existing v2 artifacts preserved. No rebuilt PDF claimed.

- Corrected Lemma 3.3(iii) to quantify the length of the specified protocol, and specialize to an optimal protocol. Repaired its proof. The earlier counterexample and correct restriction have a kernel receipt.
- Clarified the upper-bound construction in Theorem A and Theorem 5.1; no claim that the minimum is always k+1.
- Theorem 18.2: explicit depth-zero identity and depth-one check bound, and K >= 2 qualification for the Steane conclusion.
- Prior run 48491209404 completed successfully: 19 exact typed named endpoints. Kernel receipt artifact 16375022046. Reusable objects artifact 16374947192. No failed proof diagnostics remain at that head.
- Submitted six new endpoints: disk geometry, aligned moment vanishing, binary transcript counting bound, Steane complementary access and off-diagonal trace support, unique alternating subset of seed pairs. These are subclaims, not replacement proofs of entire manuscript results.
- Canonical compiler lock and workflow unchanged. Cross-commit verified-object reuse is selected from the successful run. No human-independent manuscript equivalence review or full manuscript receipt claimed.
