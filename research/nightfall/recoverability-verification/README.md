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
