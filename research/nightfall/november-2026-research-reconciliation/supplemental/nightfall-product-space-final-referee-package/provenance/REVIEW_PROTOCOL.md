# Protocol for an independent mathematics referee

## Objective
Determine whether the product-space generalization is true, nonredundant relative to literature available through 10 November 2026, and strong enough to submit. The two isolated proof components are *auditable*, not certified by their creator.

## Independent assignment A (before reading the supplied proof)
Start from Turturean's statement of the **weighted antipodal inequality** and attempt to derive an inequality for a completely arbitrary, highly biased finite product. Decide the required denominator and directed-boundary normalization before inspecting Companion A. Test the failing cases: repeated symbol pairs, unequal masses, 3+-symbol coordinates, zero certificate entries, and multiple positive weights. Compare the proof reconstruction to your own result. Execute `companion_A_two_draw/check_exact.py` only after your symbolic derivation. A counterexample to Lemma A falsifies the main theorem's stated proof route.

## Independent assignment B (before reading the supplied proof)
Start from the certificate primal and its packing dual. Construct a selector simulation where two replacement words propose **different symbols at the same physical coordinate**. Prove the selector probabilities form a simplex, preserve one-hot replacement and impose auxiliary polynomial degree ≤ d m. Only then read Companion B and run `companion_B_selectors/check_exact.py`. Attack cases N=1 and large N, and verify the scalar limit as N→∞ with finite dual support. A counterexample to Lemma B falsifies the main theorem's current certificate bound.

## Bridge and conclusion gates
Verify the third-moment/median estimate (Lemma C), sharp resampling scalar inequality (Lemma D), total L1 bound, the projection from finite to uncountable product indices, and the maxima-attainment argument. Separately inspect the random-section argument for the two-valued theorem and the adaptive conditional transcripts in the query results. Obtain a direct full-text comparison with the November 9 Huffstutler–Miloschewsky–Podder manuscript and perform a more exhaustive adjacent-field priority search.

## Suggested certified deliverables
1. A short signed referee report with precise theorem/lemma line references and proof-obligation resolution.
2. Independent source-code implementations (not copies), mathematical counterexamples if found, or a Lean proof with pinned imports and kernel receipts.
3. A dated source-to-source priority table distinguishing identical statements, stronger statements, incomparable hypotheses, and borrowed proof ideas.

**No automatic promotion:** Passing finite tests never upgrades a candidate to an independently certified universal theorem. Public submission requires human authorial approval.
