# NIGHTFALL Publication 3 — final v7.0

Adaptivity, Continuity, and the Exact Limits of Real Phase Retrieval

The manuscript establishes sharp real squared-linear causal thresholds, minimax and small-noise laws, and mixed-character projector obstructions, including zero-gain rank-at-most-one PSD feedback in dimensions n=2^k+1. See Appendix A for precise formalization scopes. New written proofs do not constitute new Lean certificates. The diagnostics are finite exact regression tests, not universal proof certificates.

## Replay

    sha256sum -c SHA256SUMS
    python3 check_phase_retrieval.py
    python3 check_extensions.py
    python3 check_mixed_character.py
    python3 check_final_extensions.py
    pdflatex -interaction=nonstopmode -halt-on-error nightfall_phase_retrieval_v7.tex
    pdflatex -interaction=nonstopmode -halt-on-error nightfall_phase_retrieval_v7.tex

The source map preserves earlier version limitations as dated history. No external publication is asserted by this package.
