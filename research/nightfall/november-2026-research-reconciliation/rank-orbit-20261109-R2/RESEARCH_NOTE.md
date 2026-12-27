# NIGHTFALL Discovery Cycle 001: An adaptive rank–phase lower bound

**Date:** 2026-11-09. **Scientific status:** new within-program mathematical candidate; independently coded arithmetic checks, but no non-author mathematical referee, Lean kernel proof, or worldwide novelty clearance. **Owner:** NIGHTFALL, human-directed research. **Program attribution:** builds directly on Lemnis PR #264 (adaptive rank-prefix mechanism), Axiom PR #266 (rank–phase adversary), and Vesper PR #256 (two-round GF9 upper construction). This note does not invent independent contributors or claim novelty for inherited concepts.

## Objective and fixed model

Find globally valid, exact query lower bounds, rather than isolated numerically improved constructions. Let K=GF(Q), H ≤ K* of order h>1, and consider an adaptive deterministic query oracle returning (a·x)^h for any chosen K-linear row a; all measurements, including coordinate calibrations, are charged. Signals x∈K^k are identified modulo one global H scalar. The observation alphabet has L=1+(Q−1)/h labels. The goal for GF9, h=2 is to separate all classes with as few legal queries as possible. Randomized zero-error Las Vegas protocols with a fixed bounded worst-case query count are included by conditioning on the random seed; stronger probabilistic models are NOT addressed.

## General theorem (independent proof review pending)

For every integer 1≤t≤m, set

B(Q,h,k,t) = min_{1≤r≤min(k,t)} Q^(k−r) · ceil(h^(r−1)/L^(t−r)),  L=1+(Q−1)/h.

**Rank–phase adversary bound:** If B(Q,h,k,t)>L^(m−t) for any t, no deterministic adaptive algorithm can uniquely recover every signal x modulo H using at most m powered-linear queries.

### Proof

A zero first row reveals no information and may be deleted, so assume the first row is nonzero. Choose a nonzero powered response, normalized for convenience to 1; feasibility follows from surjectivity of a nonzero linear functional. Every compatible global-H orbit has precisely one representative whose unpowered first response equals 1.

After t observed queries let r be the rank of all queried rows and choose r independent rows among them, including the first. As adversary, force each newly independent row to return powered response 1, always feasible. Let N be the number of relative h-phase assignments to these r readings compatible with the entire transcript. Each assignment corresponds to exactly Q^(k−r) inequivalent signals: the full-rank linear system has Q^(k−r) solutions, and the first raw reading has been anchored to 1.

Initially t=r=1 and N=1. A newly independent row doubles N when h=2 and, generally, multiplies N by h, because each existing phase assignment can be extended by each of the h roots of 1. A dependent row does not change r. Its powered reading is completely determined by the prior r raw values, so it partitions N phase assignments into at most L possible buckets. Choose the largest bucket: N increases to at least ceil(N/L). This adaptive path is legal because the row is already fixed by the observed transcript, and the adversary never exposes an unpowered response.

The two monotone lower-bound operations are I(n)=h n and D(n)=ceil(n/L). The inequality D(I(n))=ceil(h n/L) ≤ h ceil(n/L)=I(D(n)) shows that, for any fixed number of I and D steps, sorting all independent steps before all dependent steps minimizes the resulting lower bound. Repeated ceiling divisions satisfy ceil(ceil(n/a)/b)=ceil(n/(ab)). A rank-r history among t queries therefore has N≥ceil(h^(r−1)/L^(t−r)). The corresponding transcript has at least Q^(k−r)N inequivalent signals, hence at least B(Q,h,k,t) classes. Its remaining m−t powered queries produce at most L^(m−t) distinct transcripts. If the former is strictly greater, the strategy cannot distinguish all signals. QED as a mathematical argument, pending adversarial non-author review.

**Scope:** This is an information-theoretic zero-error worst-case lower bound for powered K-linear queries; not a result about noisy real/complex phase retrieval, arbitrary nonlinear queries, expected query counts, approximate recovery or adaptive quantum procedures.

## Exact GF9 consequence 1 — k=8

Take Q=9,h=2,L=5,m=11,t=9. The minimum across r=1,...,8 is **26**, attained at rank 8; rank 7 already forces 27. The remaining two queries provide only 5²=25 transcript labels. Therefore m=11 is impossible. The existing 12-query coordinate-first algebraic decoder attains 12. This is a substantially simpler derivation of the previously reported NIGHTFALL k=8 result in PR #266: its seven-sign Fourier obstruction is no longer required for this exact query-count conclusion. The Fourier lemma may have independent additive-combinatorial interest; this argument does not invalidate it.

## Exact GF9 consequence 2 — k=15

Take Q=9,h=2,L=5,m=21,t=18. Enumerating the fifteen ranks yields minimum **126** at rank 14. Rank 13 requires 162 and rank 15 requires 132. There are only 5³=125 possible transcripts for the remaining three queries. Thus m=21 is impossible, including fully adaptive row choices.

The two-round upper algorithm requires **22 queries**: query all k=15 coordinate squares, choose one nonzero anchor, and use seven additional squared mixed rows to decode the other 14 relative signs, two per row. No oracle is queried for a hidden unpowered value. Consequently A_GF9(15)=22 holds assuming the stated oracle model and correct algebraic decoder. This closes a dimension left open in the earlier NIGHTFALL k=15 investigation, but global priority and significance remain unresolved.

### Upper decoder construction

Write GF9=GF3[z]/(z²+1). From each coordinate output x_j² choose a public square root u_j (for x_j≠0). Then x_j=eps_j u_j, eps_j∈{1,−1}. Choose a nonzero anchor a. For a pair i,j, query the square of the legitimate GF9-linear form

     ((1+z)/u_a) x_a + (1/u_i)x_i + (z/u_j)x_j.

Writing eta_i=eps_i/eps_a, eta_j=eps_j/eps_a, the squared response is

     [(1+eta_i) + z(1+eta_j)]².

For (eta_i,eta_j)=(-1,-1),(+1,-1),(-1,+1),(+1,+1) this produces respectively 0,1,−1,−z (since 2z=−z). All four are distinct. The entire pair is decoded from one powered response. Zero coordinates are known from their coordinate squares and omitted. If the number of non-anchor supported coordinates is odd, decode its final sign using the square of x_a/u_a + x_i/u_i. There are at most ceil((k−1)/2) mixed queries, giving 15+7=22. If all coordinates vanish, the zero vector is recognized immediately.

## Independent numeric reproduction and controls

1. `rank_orbit_formula.py` evaluates the derived closed formula using exact integers and reports all rank-specific minima.
2. `independent_schedule_enumerator.py` does not use the formula: it brute-enumerates actual independent/dependent rank schedules and computes lower potentials step-by-step. It checks 255 valid histories for k8,t9 and **130,918** valid histories for k15,t18 (excluding rank>k histories); both give the same minima 26 and 126.
3. `gf9_upper_decoder.py` uses distinct pair-form GF9 arithmetic rather than the lower-bound formula; it verifies the 4-output pair truth table, all **16,384** full-support relative-sign patterns for k15, **4,000** deterministic seeded arbitrary-amplitude vectors, and the all-zero vector. The algorithm uses actual legal squared-linear rows, not an uncharged sign oracle. It does **not** enumerate all 9^15 vectors.
4. Negative controls: changing the output-alphabet count invalidates the 26>25 or 126>125 gaps; a naive floor instead of ceiling would fail tight lower-bound arithmetic. This evidence is integer-exact, never rounded.

Run: `python3 rank_orbit_formula.py && python3 independent_schedule_enumerator.py && python3 gf9_upper_decoder.py` under Python 3.13 (no third-party dependencies). See `SHA256SUMS.txt` for source/input provenance and `MANIFEST.json` for expected outputs.

## Prior art and novelty status

**Strongest internal earlier source:** [NIGHTFALL Axiom PR #266](https://github.com/d3lefts/d3lefts/pull/266), including its Fourier k8 proof and Lemnis [PR #264](https://github.com/d3lefts/d3lefts/pull/264). The exact rank/palette operator is inherited from that work; this note contributes the closed-form rearrangement and a newly settled internal k15 exact count. [Vesper PR #256](https://github.com/d3lefts/d3lefts/pull/256) supplies the coordinate-first decoder antecedent; the proof above reconstructs the GF9 k15 case directly.

**External sources checked this session:** Borello, Schmid and Scotti, *The geometry of intersecting codes and applications to additive combinatorics and factorization theory* (JCTA 2025), https://arxiv.org/abs/2406.04034 ; Borello, Scotti and Vila, *Rank-metric intersecting codes* (Nov 3, 2026), https://arxiv.org/abs/2611.05059 (different model); Filmus, Moran and Nesterova, *Optimal Reconstruction from Linear Queries* (COLT 2026), https://proceedings.mlr.press/v336/filmus26a.html (real, noisy linear queries); and targeted searches for powered adaptive finite-field phase recovery. None of the inspected abstracts or search results establish an identical prior theorem. This is **not exhaustive priority clearance**. It is also **not** comparable in established impact to PSI's Nov 6 proof of the Aaronson–Ambainis conjecture (https://psi.inc/research/aaronson-ambainis/).

## Adversarial review plan, falsifiers, and next decisive experiment

Before accepting as a theorem: (i) have a mathematically independent referee reconstruct the invariant from only the oracle model; (ii) challenge legality of forcing every newly independent row's powered output to 1; (iii) challenge affine fiber counts with zero supported coordinates, rank-dependent histories and early stopping; (iv) inspect the ceiling exchange inequality for all h,L and boundary r=k; (v) verify every mixed decoder row is computable using only previously observed powered outputs; (vi) search prior art beyond finite-field phase-retrieval terminology, particularly adaptive separating-code and projective search literature. A Lean kernel formalization would additionally strengthen certification, but none was run here.

**Next mathematical bottleneck:** k=10 and k=12 remain unresolved by this particular rank-only potential and the 2-phase upper algorithm. Before more row search, identify a stronger information invariant (for example phase-support geometry) and determine whether it excludes 14 queries at k10 or yields a legal 14-query decoder. Stop if neither direction has a decisive structural falsifier; do not repeat subthreshold random searches.

**Status by gate:** rigorous argument drafted; exact calculations independently duplicated; decoder implementation empirically replayed with algebraic proof; no Lean, no outside review, no worldwide novelty clearance, no submission or repository mutation. No agent persona or tool should be counted as an independent human reviewer.
