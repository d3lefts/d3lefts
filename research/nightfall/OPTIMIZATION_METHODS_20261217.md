# Optimization methods that transfer across problems

17 December 2026 · Devin Wright / NIGHTFALL  
Research synthesis from the optimization-constants work. This is a methods note, not a current record table, a new proof, or a priority claim. The examples are dated; their linked submissions and source revisions control their evidence status.

## Diagnose what holds the bound in place

A displayed bound is the output of both a mathematical object and an argument about it. Keep three possibilities separate: **the object limits the result** (change the witness), **the certificate limits the result** (change the enclosure or proof with the object fixed), or **the model limits the result** (change the allowed family, discretization, or reduction). More arithmetic precision only addresses the second case, and only when rounding or enclosure error is the issue.

For an upper certificate assembled from finitely many requirements, write the check in the form `B_i(w, c) ≤ U` for all relevant indices or cells, where `w` is the witness and `c` the certificate data. The slack is `U − B_i(w, c)`. A target decrease must survive every check, including inactive checks that can become binding. For lower certificates use the reversed inequalities or negate the bounds. This is a way to organize a search, not a theorem that the worst row stays fixed or that a local stall proves optimality.

## Three transfers, and one failure worth keeping

| Case | What changed | What had to be checked again |
| --- | --- | --- |
| [42a: Turán pure power sums](https://github.com/d3lefts/d3lefts/tree/d5e5b83a2fc167c09fe8641755926d077dd5fc89/research/turan-power-sums/2026-12-15/210-piece) ([Tao #917](https://github.com/teorth/optimizationproblems/pull/917)) | Bakeas–Pinho's reduction gives an upper bound of max(T, F). Leaving F unchanged while lowering T is not justified: F depends on T and on the phase profile. The refinement added knots and refit the phases; a tighter residual enclosure made the comparison usable at the new T. | Positive corrected denominator and a directed enclosure proving F < T at the new parameters. A floating-point trial selected the candidate; it did not certify it. Credits: Bakeas, Pinho, Vatopoulos and Canli. |
| [13a: direct worm cover](https://github.com/d3lefts/d3lefts/tree/d754d3f770bd7c47b123614613f858d2f9bc7883/research/moser-worm-cover/2026-12-15) ([Tao #931](https://github.com/teorth/optimizationproblems/pull/931), closed without merge) | The cap intercepts were governed by individual leaves rather than one common scaling constraint. Retuning the two caps separately and letting their slopes vary independently changed the quadrilateral; only seven leaf certificates needed replacement. | The asymmetric caps still had to satisfy the geometric reduction, with rotations and translations only. Both reported author-side replays checked all 3,367 leaves, not just the seven edits. A further inward move failed a leaf check. That failure limits that attempted move, not the best possible cover. Credits: Gu and Tanaka. |
| [1b: Erdős minimum overlap](https://github.com/d3lefts/d3lefts/tree/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15) ([Tao #871](https://github.com/teorth/optimizationproblems/pull/871)) | On the upper side, a first large move made the maximum **worse**. Adding competing shifts to the search and taking a smaller step gave the checked integer edit. On the lower side the governing object was not a witness at all: the exact guard rows and split tree were replayed at a tighter target under the charged cellwise lift. | The upper check covered all shifts and used the interpolation argument for the continuum. The lower check covered every remaining leaf with the same lift assumptions; a nearby stronger target failed one row. Neither the upper search nor the lower negative control proves a global barrier. Credits: Lee, Samar and the Astra Fourier reduction; see the package for full attribution. |

The transferable step isn't the optimizer or the arithmetic backend. It is the sequence **locate the binding condition → change the smallest justified part → recheck the complete statement**. An active shift in a convolution and an active leaf in a geometric cover play the same *search* role. Their verification obligations are different.

## Retrospective case studies: 18a and 88b

These are two completed attacks selected after they produced gains, not runs from the preregistered pilot or a comparison with witness search. No equal-budget control was run. They show that a certificate-first approach **can** improve a bound in two different settings, not how often it works or whether it beats alternatives.

| Case and exact baseline | What stayed fixed | Intervention and check |
| --- | --- | --- |
| [18a: PFR covering exponent, #1100](https://github.com/teorth/optimizationproblems/pull/1100) | The admissible KL row semantics, cyclic envelope and trial, and the 300-row support from the last incumbent contraction. | **Reuse the support, not the coefficients.** Solve for new rational multipliers at each admissible lower cap. Recheck positivity and equality in all 352 coordinates, including those omitted from the square solve. Each step may use only a cap justified by an already checked step. The full 557-identity chain passed; cleared-denominator integer accumulation separately checked the 50 appended steps. |
| [88b: bounded prime gaps, #1098](https://github.com/teorth/optimizationproblems/pull/1098) | The sieve architecture, analytic inputs, and basic shape of the five-prime loss region. | **Integrate the envelope instead of its worst value.** For a convex integrand on a simplex, the affine interpolant of the vertex values is a pointwise upper bound, whose integral is volume times the mean, not the maximum, of those values. This already tightened the loss at the incumbent parameter. A second change moved the admissible sieve parameter closer to its strict cutoff; replay checked the threshold inequalities again and compared the result to the exact incumbent. A separate rational subdivision checked the loss and the final comparison, not the inherited sieve argument. |

The common move was to keep the reduction and replace only the estimate that was costing slack. The practical change for future work: **record a fixed-input check before retuning any mathematical parameter**. If a draft certificate is a positive linear combination, try re-solving on its existing support before expanding the row menu. If a worst-case bound is standing in for an integral, check whether a certified average will do. Neither shortcut substitutes for rechecking the full result at the new parameters.

Both packages are author-side exact replays, without new Lean coverage or outside review. The links above identify the public baselines; they do not point to the team's new results.

## Default experiment and what to retain

1. **Freeze the baseline.** Record the exact endpoint and direction, the feasible class, the source revision and the replay command. Compare against the exact endpoint, not an easy-to-beat rounding of it.
2. **Separate the interventions.** Try a certificate-only change first when the witness looks strong; try a small feasible witness edit when the certificate is already tight. If both stall, state which family was tested before changing the model. If a prior check was too coarse, record what makes the new check stronger.
3. **Close the full certificate.** Recheck competitors, coverage, inheritance and finite-to-continuum steps as applicable. Keep a deliberately over-tight or invalid input when it usefully tests the failure path. Report the limit of that control, not a stronger impossibility claim.
4. **Keep a short entry only when it teaches something reusable.** Record the binding mechanism, the intervention, what stayed fixed, where it broke, and the evidence link. Keep witness search, exact replay, Lean scope and independent review distinct. Put decimal updates in the bound ledger, not here.

To test the method rather than just collect successes, pick unfamiliar rows before inspecting their replays, fix a time or compute budget, and record misses as well as gains. Track separately whether the improvement came from the witness, certificate, or model. This is a proposed test, not evidence that the workflow already dominates an alternative.

## Where to look

- [Flagship research synthesis](FLAGSHIP_UNIFICATION_20261202.md) for the broader program.
- [December 15–16 reconciliation](LATEST_FINDINGS_20261216.md#optimization-constants-claim-and-evidence-ledger) for the dated bound and evidence ledger.
- [Tao’s repository](https://github.com/teorth/optimizationproblems) for public bound history and review status.
- The automated receipt index records scoped Lean evidence. It does not infer these methods, rank results by significance, or turn numerical replay into a formal proof.

The earlier case studies summarize checks reported in their linked sources. For the retrospective cases, the team's replay packages were run before preparing the case summaries. AI assistance: OpenAI ChatGPT helped draft and cross-check the synthesis against the linked records.
