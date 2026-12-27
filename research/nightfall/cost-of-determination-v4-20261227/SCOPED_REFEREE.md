# Scoped referee supplement: Sections 21–23

Version 4 of *The Cost of Determination*, 135 pages. The 74-page Compact is superseded as the intended review edition; there is no page cap. The user wants substantive economy, not smaller type or squeezed title pages. This supplement does not claim end-to-end referee review or readiness for publication.

**Section 23 earns its main-text place.** Theorem 23.1 supplies the third exact realization of the common failed-purchase family in Proposition 1.1. It preserves the incidence of individual missed-row witnesses and purchases, so every subfamily has the same price and proof language; equality of only the two optimum numbers would not suffice. The field realization and its countable obstruction are distinct: the first is a fixed-vacuum variance bound, while the latter excludes all normalized positive states finite on words under the stated spatial/wave identities while retaining the full smooth field algebra.

**Minor clarity improvements, not mathematical errors:**
- Theorem 23.1, p. 64: say "after erasing any set of at most q−1 purchased labels" instead of "after any q−1 erasures". This matches the convention already stated in §1.2 and avoids a vacuous reading for small purchases.
- §23.1 p. 65: a shorter proof omits missed-mode **witnesses**, not mode equations from the purchased experiment; the original variance threshold and weights remain fixed.
- The singleton-test value obstruction on p. 65 can be sharpened by replacing the last sentence with the [eight-label threshold example](../coverage-rank-bundling-20261227/README.md). It excludes nonnegative rank-two coverage of the gate under the one orthonormal paired-test restriction, not arbitrary signed quadratics or nonorthogonal tests.

## Independent zero-variance diagnostic for Theorem 22.2

With finite real test spaces F,G⊂U and symmetric A_U, the minimum fixed-vacuum variance is zero iff

    (A_U−I)|_(F∩G)=0
    and ⟨f,(A_U−I)g⟩=0 for all f∈F,g∈G.

The theorem's minimization vanishes exactly when a common symmetric B=C exists with B|F=I and C|G=A_U. The first condition is well-definedness of the map F+G→U, f+g↦f+A_U g, and the second is its mixed-pair symmetry (symmetry on each separate space follows from I and A_U). Extend this symmetric-on-F+G map to a symmetric operator on U by taking the transpose for the opposite off-diagonal block and any symmetric complement block. Conversely any common B forces both conditions. In testing, use U containing all prescribed images; do not drop the off-span contribution. This diagnostic follows from the existing distance formula and is not a separate discovery to inflate the manuscript.

The [exact checker](check_zero_variance.py) compared these two conditions to rational feasibility of the full symmetric-matrix linear system on 360 finite menus (246 zero, 114 positive), including intersecting spaces and random symmetric operators, all passed. The all-state countable obstruction is not inferred from this diagnostic. The proof of Theorem 22.4 counts only additional wave identities, using separate continuity of scalar pairings and retaining the full field/spatial algebra. The compactness upgrade likewise requires uniform bounds on every positive word moment.

The previous suggested Ekedahl locator is already present in the actual TeX and PDF annotations (Hashimoto–Honigs–Lamarche–Vogt, Lemma 3.4); the [Compact preflight](../cost-of-determination-compact-20261227/PREFLIGHT.md) correctly records the optional bibliography improvement. No author-source changes, publication, or independent human review.
