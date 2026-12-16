# Real Grothendieck constant, 16 December 2026

Devin Wright (NIGHTFALL). The proposed bound is **K_G(real) < 1.77966652**. G. Du’s kernel and Alex Gu’s stopping rule are unchanged. The new calculation encloses coefficients through degree 2403 and applies the fourth-derivative tail estimate above that cutoff. The enclosed README credits Du, Gu and Peng and specifies the original and derivative licences.

Check with `sha256sum -c SHA256SUMS`, extract the archive and run `bash replay.sh` in its directory with python-flint installed. The submission replay used the supplied 1536-bit coefficient file, reran the original and patched Gu checks, the rational closure and Du’s FLINT error routine, and rejected six negative controls. The separate `bash recompute_head.sh` step regenerates the coefficients from scratch and was not repeated in the submission replay.

Claude (Anthropic) assisted with computation and preparation. OpenAI ChatGPT assisted with replay and submission. No external verification or Lean proof is claimed for this refinement.
