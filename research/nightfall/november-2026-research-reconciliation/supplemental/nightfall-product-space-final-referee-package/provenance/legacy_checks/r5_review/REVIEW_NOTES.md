# Product-space influence — public technical preprint, R5 final-review candidate

**Author:** Devin J. Wright  
**Date:** 2026-11-10 UTC  
**Status:** Final-review candidate only. Not submitted; not a formal proof certificate; not an independent human referee report.

## Contents

- `Wright_Product_Space_Influence_R5_Review.pdf` — controlling, 22-page typeset preprint.
- `Wright_Product_Space_Influence_R5_Review.tex` — stand-alone LaTeX source; embedded links and bibliography.
- `exact_two_value_check.py` and `exact_two_value_result.json` — exact-rational, exhaustive finite check.
- `random_finite_checks.py` and `random_finite_result.json` — deterministic seeded numerical/LP checks.
- `REVIEW_NOTES.md` — this revision log, limitations and replay instructions.
- `SHA256SUMS.txt` — checksums for all the other included files.

## Main results presented

**Theorem 1 (product-law low-degree influence).** For |f| <= 1, interaction degree d >= 1, and variance V > 0, the manuscript argues max_i I_i(f) >= c_prod V^(5/2)/d^6 without any lower bound on coordinate atom masses or alphabet-size restrictions. Its constant and proof structure inherit Turturean's Boolean-cube inequalities; the direct transfer and competing-symbol selector mechanism are the new components being submitted for external audit.

**Theorem 2 (two-valued functions).** Replaces the prior reviewed coefficient 4/pi^2 by **1**: max_i I_i(g) >= Var(g)/d^3. Finite-product proof: a disjoint-block restriction plus the published pointwise sensitivity bound gives bs(g) <= d^2; a maximal-term tree gives D(g) <= d*bs(g); general-product OSSS gives Var(g) <= D(g)*max I_i(g). The appendix states a range-preserving approximation for arbitrary index sets. Degree/block-sensitivity reductions already exist in the literature; this result is *not* represented as a globally original principle or priority claim.

**Additional claims.** Monotone refinement; potential-driven prediction of quantum acceptance probabilities with T^7 or T^6 dependencies; sparse graph-edge applications. The query-complexity arguments build on existing Boolean-cube and completion-framework work. No claim that the fair-cube query exponents are globally new.

## Revision history relative to uploaded November 10, 2026 review PDF

1. Incorporated the stronger two-valued constant 1 (rather than 4/pi^2) with a direct proof and explicit OSSS normalization.
2. Added a self-contained block-sensitivity, maximal interaction term, whole-symbol decision-tree and arbitrary-product transfer appendix.
3. Corrected the comparison between the leading T^6 and T^7 estimates: T*sqrt(delta) > 0.698380700537..., rather than T*delta > 0.70. This compares leading expressions only, omitting ceilings, additive overheads and n cap.
4. Expanded the adaptive threshold-tree potential argument, including the exact telescoping identity for one globally fixed threshold function and the Jensen error accounting.
5. Expanded prior-art attribution to Turturean; Girish--Mittal--Nehoran--Raz; Filmus--Hatami--Keller--Lifshitz; Dafni--Filmus--Lifshitz--Lindzey--Vinyals; OSSS; and Huffstutler--Miloschewsky--Podder.
6. Clarified which statements are imported, new proof mechanisms, consequences and novelty candidates.
7. Repaired a stale appendix cross-reference and resolved a duplicate equation number.
8. Added exact and randomized finite checks, with scope warnings.

## Independent checks completed within this review

- `python3 exact_two_value_check.py`: exhaustively checks **all 4,096** Boolean functions on a 2x3x2 nonuniform product with rational coordinate probabilities. Reports zero violations of max I_i >= Var/degree^3 (degree zero cases are constant, handled separately), minimum exact ratio 1. Uses `fractions.Fraction` and exact ANOVA decomposition. The fixed chosen law is one test environment, not all probability vectors.
- `python3 random_finite_checks.py`: 300 seeded 2x3x2 nonuniform random cases. Checks the low-degree real-valued theorem's numerical inequality, finite certificate LP costs, a weighted two-draw inequality and the strengthened Boolean consequence. Its minimum observed ratio to the main theorem is ~147729, so **these finite cases are very far from testing the claimed sharp scale**. A weighted-inequality slack of -1.11e-16 is float-roundoff, not a mathematical counterexample.
- `latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error Wright_Product_Space_Influence_R5_Review.tex`: completed. The final compile log has no unresolved references or overfull/underfull box messages. PDF page images were inspected for layout defects.
- Independent numerical recomputation confirms c_prod = 0.0012012506940397459, c_ord = 0.0006437483067505514, T^6 prefactor = 15503.412768..., T^7 prefactor = 22199.085335..., and leading crossover = 0.698380700537....

**A finite checker is not a certificate of a universal theorem.** In particular no code in this bundle independently proves the weighted antipodal transfer, Chebyshev selector construction, all-rank median argument, arbitrary-index-measurability statements, or adaptive-query guarantees.

## Outstanding before public submission

1. Independent expert proof review of Lemmas A--E, especially the third-moment/weight-removal constants and the arbitrary-index range-preserving transfer.
2. Direct version-matched side-by-side comparison with the three-author Huffstutler--Miloschewsky--Podder manuscript, including all claimed query bounds; an identifiable public file alone does not settle priority.
3. Specialist comparison of the **exact quantitative** coefficient 1/d^3 and whole-symbol tree bound with Dafni et al. and earlier general-product degree/sensitivity literature. Prior art already contains the general-domain block-sensitivity mechanism.
4. Confirm release authorization, authorship/AI disclosure, journal/arXiv norms, and responsibility for statements. No public submission was performed.

## Replay

Run from the directory containing all files:

```bash
python3 exact_two_value_check.py > check_exact_replay.json
python3 random_finite_checks.py > check_random_replay.json
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error Wright_Product_Space_Influence_R5_Review.tex
sha256sum -c SHA256SUMS.txt
```

The exact checker uses only the Python standard library. The random checker requires NumPy and SciPy. SHA verification should be done before recompiling if checking the distributed binary PDF; rerunning LaTeX may produce binary PDF changes due to metadata even when mathematics and page layout are unchanged.

## Selected source links

- Turturean, arXiv:2611.09773v1 — https://arxiv.org/abs/2611.09773v1
- Girish--Mittal--Nehoran--Raz, arXiv:2609.35327v1 — https://arxiv.org/abs/2609.35327v1
- Dafni et al., arXiv:2010.07405 — https://arxiv.org/abs/2010.07405
- O'Donnell--Saks--Schramm--Servedio, arXiv:cs/0508071 — https://arxiv.org/abs/cs/0508071
- Huffstutler--Miloschewsky--Podder, cited manuscript — https://github.com/Complexitygarden/complexitygarden.github.io/blob/main/Papers/simple_aa.pdf

Full citations and further references are embedded in the preprint.
