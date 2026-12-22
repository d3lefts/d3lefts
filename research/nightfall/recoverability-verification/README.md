# Recoverability author-side verification
Dedicated verification branch, 22 December 2026. This directory contains the
Lean source for the checked core of A Structural Theory of Recoverability and
a new arithmetic integration attempt. It does not claim formalization of the
entire manuscript or independent human review. No manuscript or private
research notes are included. CI success of the core and the arithmetic
endpoint are reported separately.

The second core revision adds the signed Laurent admissibility layer:
real-to-rational non-diagonal witness transfer including zero support,
integer kernel spanning lists, and a finite Boolean direction test whose
completeness follows from the supplied rational span certificate. The
computed row-reduction basis certificate is still a distinct implementation
obligation. A commit marked [core-only] audits the expanded core without
starting a duplicate external arithmetic build; the original full run
continues independently on its immutable earlier commit.

The third core revision checks the normalized two-half Gram reduction,
including propagation along recovered-edge paths, the unit-disc constraint,
an explicit Gram realization of every point of the disc, and the exact
disc-or-point fiber for labelled coherence observations. Positivity confinement
of arbitrary competing density matrices and Pauli/Walsh reconstruction of
the Gram entries remain explicit hypotheses/obligations. It also extends
signed template admissibility to every field that embeds into the reals.

The fourth core revision checks the exact numerical product-profile calculus:
arbitrary finite sorted-product curves are equivalent to normalized
nondecreasing log-concave curves; the sharp two-order powered envelope
has a constructive converse including zero endpoints; the three-factor
and singleton/pair regions are exactly characterized; and the optimal
budget allocation removes the smallest factors. These are the numerical
parts of the physical results and do not assume or prove that an arbitrary
local quantum region attains the factors in the profile.

The fifth core revision closes the exact asymmetric and above-split
sign-table existence lemmas. It uses the intermediate value theorem
directly at the upper boundary rather than an angle-subsequence argument.
It also supplies a rational signed-root catalogue transport through every
real embedding. The arithmetic integration now audits both the general
parameter extraction and its rational-admissibility real-embedded
specialization. The physical support geometry and CPTP optimality are
still separate proof obligations.

The sixth core revision replaces the unverifiable span premise in the
Laurent direction decision with a finite rational matrix certificate.
For A with kernel generators B, the certificate checks A B=0 and
B C+D A=Id. Soundness and existence for every genuine integer spanning
list are kernel-checked. The exact Python RREF generator supplies C,D;
CI evaluates the Lean Boolean certificate on all 800 generated systems
and a deliberately incomplete list. This verifies emitted certificates,
not a line-by-line formalization of the Python row-reduction code.

The seventh core revision composes all support checks with finite signed
label enumeration. A fully checked catalogue returns `some true` or
`some false`, both semantically exact; invalid or incomplete matrix
certificates return `none`. Existence of complete certificate data is
proved for every instance. The arithmetic checked endpoint composes this
result with EFSC for real-embedded number fields. The certificate-producing
preprocessing and execution over a concrete effective representation of
a general number field remain distinct from this correctness theorem.

The eighth core revision adds the exact higher-dimensional counterexample
(Proposition 13), including the explicit torsion-grid injection and
persistent collision, as well as the univariate asymptotic example.
It also proves the full numerical extremum of Corollary 34 by Young's
inequality rather than differentiating; the maximum and its limit of
one half are verified. The physical attainment assumptions remain
separate from these numerical statements.

The ninth core revision closes the static width component of Theorem 44
for nonempty irredundant affine arrangements over infinite fields.
Finite noncoverage gives the component-refinement and accepting-leaf
lemmas; rank-nullity and range coordinates give the matching lower and
upper bounds. Zero padding makes the width-m model exact, and the lower
bound allows any finite number of competing clauses. The general local
cohomology lower bound on adaptive charge is still not formalized.
