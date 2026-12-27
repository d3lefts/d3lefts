# NIGHTFALL / Wright Certificate Engine v2 — independent audit notes
**Date:** 10 November 2026  
**Status:** Provisional technical audit; not an independent human referee report or Lean proof  
**Inputs:** `Wright_Certificate_Engine_v2.pdf` (SHA256 `aca30a6b0b94161a133cf61835c78789e6f939fa766e00d99dba7d3e7cbb8569`); `Wright_Certificate_Engine_v2_source.zip` (SHA256 `432138ad2a3aed6fcd18628753d8eee13dbc545f6d0e5fa791e1e30f0f57ab71`).

## Verdict
The manuscript has a coherent, promising structure that exceeds the scope of the previous `Adaptive Observation and Interaction Activation` discussion draft. The most distinctive proposed result is the **localized two-sided inequality** (Theorem 1.3):

\[
V_1V_0\le\sum_j\sqrt{I_j(g)P_jQ_j}.
\]

The proof chain from Turturean's *weighted antipodal inequality* (Theorem 4.3 in arXiv:2611.09773), through conditioning of independent pairs on unordered symbols, to product all-pairs (Theorem 1.2) and localized weight removal (Lemma 4.1) has been inspected without finding a contradiction. No claim of global originality or independent theorem certification is made here.

## Direct tests
- The uploaded `checks/audit2.py` ran and reproduced exactly: `V=2943/16384`, `I=[183/1024,15/4096]`, `L=[93/128,15/512]`, certificate-overlap squared `0.8186142140`, and empty exceptional-coordinate set `R`. Its 7-bit fair-selector construction passed all 128 fixed coordinate subsets and exact Fourier degree 3. Its 1,200 randomized product tests of level crossing gave maximal observed ratio 0.249743.
- New separately implemented `independent_checker.py`: exhaustive over all 14 nonconstant Boolean functions on two binary inputs, all feasible row choices with components in `{0,1,2}`, and coordinate masses `(4/5,1/5)` and `(2/7,5/7)`. Checked 14,912 row configurations against Theorem 1.3 and 59,648 weighted all-pairs configurations using **exact fractions** for the latter. Zero violations. The localized square-root test used floating-point evaluations from exact fractional inputs, so it is **not** an interval-arithmetic proof.
- Not completed: the uploaded 1,500-trial SciPy stress tester `checks/localized_test.py` exceeded its initial runtime window. This is not a reported failure; do not claim it completed.
- These checks do not test the full median argument, every higher-degree input, or arbitrary measurable spaces.

## Required repairs before publication
1. **Theorem 1.8(c), quantifiers.** As worded, the minimum exact fixed query set for *a* degree-`d` Boolean function is said to lie above `2^d-1`. That is false for arbitrary functions: AND of `d` bits has exact degree `d`, but its minimal fixed query set has just `d` bits (`d=2` gives 2 rather than 3). Replace with a statement about the **maximum, over Boolean functions of degree at most `d`, of the minimum cardinality of a determining set**. Moreover, use the stronger known lower bound `3·2^{d-1}-2` due to Chiarelli–Hatami–Saks (Combinatorica 2020) instead of `2^d-1`; Wellens's `4.394·2^d` is the sourced upper bound.
2. **Scope of adaptive observation.** Theorem 1.8(a) and Proposition 9.1 explicitly prove the greedy query bound for **finite products**, while the abstract says it holds on every product space. Either prove the extension with measurable conditional policies and countable observations, or restrict the abstract accordingly. Theorem 1.5 already handles arbitrary index sets; that alone is not a formal construction of a measurable decision tree.
3. **Prior-art framing.** Read-once fair-bit decision trees of depth `d` depending on `2^d-1` relevant variables were explicitly noted in Chiarelli–Hatami–Saks (2020). The fair-bit pointer hierarchy is useful as a transparent quantitative counterexample but must not be advertised as a newly invented tree structure. The per-query explained-variance inequality may warrant novelty examination separately.
4. **Significance distinction.** Theorem 1.7 is a level-**crossing** lower bound, not an improved `V^2/d^4` resampling-**influence** theorem. The paper correctly notes this distinction in Remark 7.1; preserve it in the abstract and any release announcement.
5. **Certification.** Neither the source ZIP nor the PDF contains a kernel-certified proof of the new localization, generalized row bound, median, level-crossing, or adaptivity theorem. Verification scripts are selective. Cross-check the critical all-pairs conditioning and Chebyshev/LP row construction independently before submission as a theorem result.
6. **Reproducibility.** Pin Python/Numpy/SciPy versions; package all referenced companion checkers or provide immutable references, and include source-to-PDF hash receipts. The uploaded source archive has only four scripts and the TeX, and the draft references companion outputs not bundled in that archive.

## Prior art checked on 10 November 2026
- David Turturean, *A proof of the Aaronson–Ambainis conjecture*, arXiv:2611.09773 (submitted 6 November 2026): https://arxiv.org/html/2611.09773 ; weighted antipodal inequality, Section 4.
- Ryan O'Donnell, Michael Saks, Oded Schramm, Rocco Servedio, *Every decision tree has an influential variable* (FOCS 2005): https://www.microsoft.com/en-us/research/publication/every-decision-tree-has-an-influential-variable/ ; product-space decision-tree influence results already exist.
- John Chiarelli, Pooya Hatami, Michael Saks, *An asymptotically tight bound on the number of relevant variables in a bounded degree Boolean function*, Combinatorica 2020: https://arxiv.org/abs/1801.08564 ; known `3·2^{d-1}-2` construction.
- Jake Wellens, *Relationships between the number of inputs and other complexity measures of Boolean functions*, Discrete Analysis (2022) (as cited in supplied source); relevant-variable `4.394·2^d` bound verified via supporting references.
- Uma Girish, Kunal Mittal, Barak Nehoran, Ran Raz, *Distributional Variants of the Aaronson–Ambainis Conjecture*, arXiv:2609.35327, 28 September 2026: https://arxiv.org/abs/2609.35327 ; bias/slice equivalence, though not the claimed fully uniform constants.
- Huffstutler, Miloschewsky, Podder, *A short proof of the Aaronson–Ambainis conjecture via the completion framework*, arXiv:2611.12795, 9 November 2026: https://arxiv.org/abs/2611.12795 ; nearby recent independent framework.

## Next decisive review
Ask a separate referee to reconstruct the weighted all-pairs conditioning and localized weight-removal proof without seeing the supplied proof, then to independently verify the generalized Chebyshev row bound (Lemma 8.1) and arbitrary-index-set limit (Section 8.3). Search specifically for weighted fractional-certificate inequalities equivalent to Theorem 1.3 predating November 2026. Formalization should begin with Lemma 4.1 and Theorem 1.2, retaining the borrowed Turturean antipodal theorem as an explicitly imported input.
