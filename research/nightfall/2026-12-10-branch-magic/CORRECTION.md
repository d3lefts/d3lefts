# Proposition 6.6 — correction (2026-12-10)

Original PDF SHA-256: d19e0d1890e602c97e826ba4473f876a61d4aa3c1a0f518223476a943b462944; p. 10, Proposition 6.6.

The original claim omits the small-noise qualification and assumes implicitly M > 0. The previous consolidated repository manuscript, `research/nightfall/2026-12-09-branch-magic/manuscript/Branch_to_Find_Magic_to_Hide_Complete.tex`, already correctly states the claim for sufficiently small positive noise and positive M. Preserve both versions. Original counterexample kernel receipt: https://github.com/d3lefts/d3lefts/actions/runs/48485969608 (artifact 16372736977).

## Replacement statement

Suppose K contains a segment of length L > 0 and the Euclidean operator norms of the linear repertoire are bounded by M > 0. For every δ ≥ 0 and every finite deterministic adaptive protocol using this repertoire with per-reading adversarial errors at most δ, its worst-case Euclidean error is at least

$$\min\{\delta/M,L/2\}.$$

In particular, for 0 ≤ δ ≤ ML/2 the lower bound is δ/M. The sharp linear asymptotic rate in Theorem 6.5 and Proposition 6.6 is unchanged.

## Proof

Put r = min(δ/M,L/2). Choose two points on the segment at distance 2r. At a shared history, the deterministic selector chooses the same readout for both. Their noiseless replies differ by at most 2Mr ≤ 2δ, so their midpoint is an admissible reply for each point. Inductively the entire observed history can be made identical for both points, regardless of the finite number of reads. The decoder therefore returns the same output for both, and the triangle inequality forces error at least r at one point. This also works with arbitrary M-Lipschitz adaptive readouts.

The formal model in CorrectedStatements.lean represents a segment by a distance parameter and stores histories newest-first. Its conclusion is an explicit legal history and state attaining the bound; this implies the worst-case bound. A Euclidean line segment has such a distance parameter, and a bounded linear readout has the required Lipschitz inequality by its operator norm. These routine specialization facts are not separate audited endpoints in this unit. The original counterexample is retained. This is an authorized erratum, not independent review or a replacement PDF; the exact revised manuscript must be frozen and reviewed before manuscript-wide certification.
