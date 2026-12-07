# V3.3 reviewer guide

## Central addition
Theorem 7.9 (bridge elimination without singular-grade loss), followed by Corollary 7.10 (global maximal-grade proper-vertex Ward law), appears in subsection 7.2, immediately following the counterexample. The earlier mathematical results are unchanged; the subsequent statements have been renumbered. Audit the three local moves: contraction on a fixed or singular face, a dart slide across a running-face bridge, and suppression of a resulting bivalent vertex. The proof uses the same five-count grade as Theorem 7.3 and the global one-boundary maximizer of Corollary 7.7. The relevant antecedent is Remark 38 of Hekkelman–van Nuland–Reimann, arXiv:2512.14581v2. The first maximizer-inclusion question is not proved here.

## Reproduce
Use Python 3, with no third-party Python packages. From the extracted archive run:

```sh
sha256sum -c SHA256SUMS.txt
for f in common_geometry_*_check.py; do python3 "$f"; done
latexmk -pdf -interaction=nonstopmode -halt-on-error A_Common_Geometry_v3.3.tex
```

The bridge-removal checker imports the dart-cycle, face-color and connectivity routines from `common_geometry_grade_check.py`. It exhausts fixed-pairing rotation permutations with 1–3 internal edges and 1–3 marks, retains connected valence-at-least-three one-boundary maps with bridges, then tests every running/singular internal-face designation. It additionally samples 3,000 seeded rotation permutations with 4–8 edges and 1–3 marks; only the eligible maps contribute tested designations. Expected output is in `common_geometry_bridge_removal_check.log`: 28,256 exhaustive and 337 seeded designations; 58,644 total successful surgeries, each tested for both type-10 count conventions. Every tested surgery preserves loop order, face correspondence and minimum valence, strictly decreases bridge count, and checks the two coefficient inequalities ensuring nondecrease of the grade for every p >= 0 and d > 0. The finite audit is author-side and does not replace the mathematical proof. All eight unchanged checkers were replayed for V3.3; fresh logs are included.

## Review targets
- Verify the face-permutation splice, the terminal-block orientation and the weight accounting in the two type-10 conventions.
- Verify the restriction of the previously proved all-genus ordinary insertion/deletion pairing to the bridgeless sector at the unrestricted maximal grade.
- Distinguish upper-exponent maximizers from actual asymptotic growth, and the proper-vertex identity from the separate maximizer-inclusion conjecture.
- Check the external source's model and singular count conventions; assess novelty independently. No definitive priority, Lean certification, human referee verification, or persistent DOI is claimed.
