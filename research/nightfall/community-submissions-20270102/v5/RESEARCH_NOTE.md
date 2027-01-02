# NIGHTFALL v5 — The Arithmetic Cost of Determination
2027-01-01 UTC. Research proof companion for the OpenAI math arithmetic-tensor-curve
family. Devin J. Wright / NIGHTFALL Research, AI-assisted. Unsubmitted.
This source-only package retains all four prior native valuation layers.

## Three different information costs

Let P be a finite meet-semilattice of candidates, and let each binary observation
be monotone and preserve pairwise meets (a positive response on a and b implies
a positive response on their meet). Write J(P) for the elements with a greatest
strict predecessor; in a finite lattice these are precisely the classical
join-irreducibles. A read hitting a gap j is true at j and false at every strictly
smaller candidate. Such a read is exactly the principal test j ≤ target.
Consequently a single read cannot hit two distinct essential gaps.

1. **Universal nonadaptive identification.** Under ANY admissible relation R(X,Y)
   of competing fault masks, every essential gap must have a selected read
   outside X∪Y. This condition is necessary and sufficient, not a union bound.
   With e visible erasures and t hidden false reports: every gap requires exactly
   q=e+2t+1 independent indexed representatives (provided supply). The minimum
   number is q |J(P)| and the exact additive price is the sum of the q cheapest
   eligible reads in each gap class, with nonnegative prices. An explicit decoder
   uses more than t surviving positive bits in each gap class. The target in a
   finite lattice is the join of the decoded positive join-irreducibles.
2. **Named-target proof.** A certificate for a specified candidate a is sufficient
   iff all adjacent lower and upper covers of a are distinguished under every
   pair of admissible masks. Positive tests separate lower covers; a single
   positive test may cover several. Negative tests separate upper covers, and
   cannot separate two distinct upper covers. Under mixed erasures/errors each
   adjacent cover needs q distinguishing reads. Thus proof pricing is a lower-cover
   weighted multicover plus disjoint upper-cover choices, not necessarily
   universal-identification pricing. In a finite chain of N candidates one needs
   at most two specified answers (one at each available adjacent threshold).
3. **Adaptive identification.** On the ordered chain of N candidates, fixed
   threshold identification requires N−1 internal thresholds. A decision tree
   has depth at most d iff N ≤ 2^d, when all thresholds are available.
   The Lean construction executes balanced binary search, and the lower bound
   counts output labels. Exact adaptive depth is ceil(log2 N) for N ≥ 1.
   Depth theorem is noiseless; no claim of adaptive optimality with arbitrary faults.

Example: for the ideals (p^0),...,(p^1023) of a domain with nonzero nonunit p,
fixed identification costs 1023 threshold queries; adaptive identification costs
10; a proof of a specified interior candidate costs 2. Each threshold is literally
a colon-unit observation, not just an abstract chain encoding. Product composition:
J(P×Q) ≃ J(P) ⊔ J(Q) (disjoint sum), so the universal minimum test count is additive
under independent finite lattice products. General adaptive pricing outside chains
remains open.

## Exact correlated-outage optimization

The v4 cap algorithm transfers unchanged from maximal centers to essential gaps.
Offers are indexed pairs of query and readout; each belongs to a known disjoint
public failure group. With g visible group failures, e visible individual erasures
and t hidden false reports, the exact budget algorithm is as follows at each gap:
enumerate integer caps z up to available supply; retain the cheapest min(z,n_j)
offers within each group j, then take the q+g*z cheapest pooled offers. Minimize
among feasible caps and sum independent gap optima. Group outages may be shared
across different gaps; all gaps must survive all allowed outages. Arbitrary
overlapping/hidden masks still obey the exact pair-of-masks distinguishability
criterion, but the grouped greedy optimization is NOT claimed for them.

## Native arithmetic and the price of a reusable physical panel

For any submodule N of an A-module and vector x, N.colon {x} = top iff x ∈ N.
The existing native maximal-center covering theorem tests this transformed
ideal using the same panel. At a maximal center c, the local response means
there exists s outside c with s*x ∈ N. Multiplying witnesses proves meet
preservation. The actual v3 blocked predicate applied to N.colon {x}, negated,
is precisely this read for an eligible valuation hitting c.

Two levels of pricing are kept separate. For a finite candidate family embedded
in the submodule lattice, every essential gap has a native witness at some
maximal center. The stronger ambient-cover result needs the gap to be a genuine
cover in the full submodule lattice, not merely a cover among sampled candidates.
For any genuine cover B < J and x∈J\B, (B:x) is maximal, independent of x.
Every local query separating B and J MUST belong to this unique center;
queries at other centers cannot help, even if the queried vector is outside J.
Conversely that center distinguishes B,J. Hence with all query vectors
available, a reusable physical panel needs exactly the distinct centers forced
by the essential gaps, not one physical device per gap. Different gaps at the
same center reuse devices. Deduplicating that center image gives an exact
nonnegative additive device-price theorem with r erased devices (r+1 per
required center). Query repeats and devices have separate prices: general linked
activation-plus-per-query tariffs, arbitrary dictionaries restricting
which query runs on which device, and simultaneous hidden device-level faults
are not discharged by simply adding the two independent optima.

Finite universal binary identification of the *whole* submodule lattice is
possible iff that lattice is finite. In particular, any nonzero nonunit of a
domain generates infinitely many distinct principal powers. Thus a finite
maximal spectrum does not imply finite whole-ideal identification, even though
each individual membership query may have a finite reusable panel. Finite
quotient lattices or explicitly bounded meet-closed families avoid this obstacle.

## Genuine upstream Čech consumer

The earlier Deck/DiskSupport module defines the exact denominator ideal from the
original proof of disk_local. DiskDetermination proves
    (cochainDenominators x : s) = cochainDenominators (s • x).
Thus the transformed queries for recovering the actual entire denominator
ideal are native scaled-cochain valuation observations. The recovery theorem
requires a finite candidate family containing the actual denominator ideal,
and selected observations satisfying the formal separation criterion. It then
identifies that ideal under the declared faults; it asserts neither that
arbitrary upstream cochains have a bounded finite model nor a new unconditional
arithmetic-tensor, Langlands or RH conclusion.

## Prior art and claims

The order-theoretic skeleton has clear classical antecedents.
Adler, Rupp and Schmid, *The class of algebraically closed p-semilattices is
finitely axiomatizable*, Algebra Universalis 70 (2013), §4, explains minimal
Boolean extensions using join-irreducibles, including the obstruction from
their lower neighbors (doi:10.1007/s00012-013-0251-2,
https://boris-portal.unibe.ch/bitstreams/c6ba1b1d-7b15-430b-bea2-e9ddebbb03b9/download).
Fornasiere and Moraschini, *Intuitionistic Sahlqvist theory for deductive systems*,
Lemma 5.5, gives irreducible separation in finite semilattices
(https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2EE346ECC9B05F7E4D5C81354BF5C1E5/S0022481223000075a.pdf).
Goldman and Kearns, *On the Complexity of Teaching*, JCSS 50 (1995), introduces
the target-identifying teaching dimension (doi:10.1006/jcss.1995.1003).
Binary coding distance and binary search are classical. These are not claimed as
NIGHTFALL discoveries. Candidate contributions are the exact fault-aware
arithmetic/valuation specialization, cover-local certificate pricing,
physical-center reuse theorem, group-cap optimization over essential gaps,
and actual Čech colon bridge. Global priority and external review are open.

## Reproduction

Upstream commit a2bbc6fd79ca59f967fa6599169d1e688ca75185.
Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52);
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The 14 unchanged original sources are verified as exact Git blobs.
The full source patch is additive; no upstream theorem modified.
Use replay-v5.sh with the pinned compiled Mathlib dependency environment.
This is a replay of the specified native dependency slice and its added modules,
not a build of the entire OpenAI math repository.

Native verification: 32 source modules rebuilt in a fresh source-only directory
(14 unchanged original modules, 8 added v1–v4 modules, 10 added v5 modules);
20 independent leanchecker replays passed (two original and all 18 added modules).
All 130 named theorem endpoints (58 new) passed the standard-axiom audit.
The independent checker exhausts 121 finite meet-closed systems on three ground
points, 2,996 fixed dictionaries, 16,368 named certificate cases, 92,409
correlated mask cases, 791 exact price comparisons, 131,328 chain search
comparisons and 7,921 finite product counts. These tests complement Lean;
they do not prove novelty or benchmark upstream runtime.
