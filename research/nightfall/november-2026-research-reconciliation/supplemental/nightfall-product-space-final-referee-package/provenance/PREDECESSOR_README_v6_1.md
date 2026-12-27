# NIGHTFALL product-space influence: consolidated technical preprint v6.1

v6.1 merges the R5 revision (made by another AI system) into the v6.0 consolidated structure. It is 20 pages.

## Changes from v6.0
- **Theorem 2** is strengthened from 16V/(π⁴d⁴) to **V/d³** on arbitrary product spaces. The proof uses three steps: disjoint blocks give bs ≤ d²; whole-symbol decision trees built from maximal interaction terms give D ≤ d·bs; and the OSSS inequality Var ≤ Σ δᵢ Iᵢ, normalization verified against the original paper, finishes it. Lemma F extends the result to general products. The old d⁻⁴ route is kept as Remark 10.4, as a consistency check.
- **Correction:** the v6.0 claim that the decision-tree route gives only V/d⁶ on alphabets with three or more symbols was wrong, and it is withdrawn (Remark 10.5). Theorem 2 is presented as a corollary of established mechanisms (Nisan–Szegedy, Midrijanis, OSSS, Dafni et al.).
- From R5: the potential-telescoping step in Lemma E is now explicit; the T⁶/T⁷ crossover is stated as T√δ > 0.6984; and the Grimmett–Janson–Norris reference is added.
- **Unchanged:** Theorem 1, every constant, and all the query results.

## Checks
- `checks/archived/`: the four exact scripts from the earlier bundles, all re-run with passing results.
- `checks/independent/stress.py`: 4,912 checks with 0 failures, as reported in v6.0.
- `checks/independent/two_value_check.py` (new): exact-rational checks of bs ≤ d², D ≤ d·bs, the OSSS step, and max I ≥ V/d³, on random multi-symbol, highly biased products. 3,393 cases, 0 violations; the minimum ratio of exactly 1 is attained only by degree-one cases.
- `checks/r5_review/`: R5's own scripts, replayed with passing results.

## Status
Complete written proofs. Not human-refereed, not Lean-formalized, and global priority is not established. Nothing has been submitted or posted.
