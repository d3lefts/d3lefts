# Global Self-Projection — manuscript and replay archive

Devin J. Wright / NIGHTFALL. Provenance revision, 2026-12-06. Title: *You Are Living in a Computer Simulation: A Mathematical Theory of Global Self-Projection*.

The manuscript has the same mathematical results as the preceding editorial version. This revision cites the author-supplied GE v6 LaTeX source rendering and includes it alongside both later split v1.0 manuscripts and distinguishes the historical GE v5 digest from the original manuscript and the Structure v1.1 citation from the later causal-ledger lineage. The ten checker scripts and recorded outputs are preserved byte-for-byte from the preceding provenance archive; they were not rerun in this citation-only revision. `check_prop_7_3.py` is a new finite exact control for both entropy formulas and the attaining conditional product mixture. See `SOURCE_INDEX.md` for immutable companion paths and their evidence boundaries.

## Replay

Run from this directory, with Python 3.10+ (standard library only), GNU coreutils, and a TeX Live installation with the packages in the preamble:

```sh
sha256sum -c SHA256SUMS
for f in check*.py; do
  PYTHONHASHSEED=0 python3 "$f" > /tmp/gsp-check-output.txt || exit 1
  diff -u "${f%.py}.txt" /tmp/gsp-check-output.txt || exit 1
done
pdflatex -interaction=nonstopmode -halt-on-error Global_Self_Projection.tex
pdflatex -interaction=nonstopmode -halt-on-error Global_Self_Projection.tex
```

Use a clean copy for compilation; PDF bytes may vary with TeX version, build metadata and timestamps. The full review ZIP includes the main PDF and all three supplied companion PDFs, all covered by the manifest. No updated repository patch or public deposit is asserted.

Primary replay controls:
- `check_full_activation.py`: reversible world, Theorem 8.4, 65,280 fixed-action permutation evaluations, 620 budget/horizon pairs, 85,937 posterior fibers.
- `check_prop_7_3.py`: exact rational-log identities and attaining mixtures, 12 dimensions.
- `check_activation.py`: intervention completeness and signature partitions, nonlinear rectangle checks, plus a numerical entropy sanity check.
- `check_gsp_v1.py` through `check_gsp_v4.py`, `check_revision.py`, `check_single_trajectory.py`, `check_final.py`: historical construction and negative controls, freshly replayed. Some checks concern earlier versions of the examples; they are not evidence for a universal theorem.

All current proofs remain author-side; finite tests and AI reviews are not independent human refereeing, global priority clearance, or Lean certification. No publication or DOI is asserted.
