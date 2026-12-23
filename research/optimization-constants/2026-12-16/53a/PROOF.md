# The rank-three Davenport constant is at most 463/142

**New lemma.** Every 79-term sequence in `C_7^3` has a nonempty
zero-sum subsequence of length at most 9. In particular the 77-case in
Eriksson's global bound improves from D(C_77^3) ≤ 249 to ≤ 248.

This is an r=2 extension of the p=7 reserve-and-absorb argument of
[Lluís Eriksson](https://github.com/lluiseriksson/davenport-c53-steinitz/blob/0ecb48741c3068a0140c70d56362acf8285ad379/paper/main.tex).
We retain his other local estimates, including s_≤8(C_7^3) ≤ 87 and
η(C_7^3) ≤ 97 (Theorems 3 and 1, respectively, the latter at p=7,r=0),
and retain his finite-to-uniform argument.

## 1. Notation and preliminary extraction

Let R₀ be the group algebra F₇[C₇³], with augmentation ideal J.
Put t_i=[e_i]−1 for the three standard basis vectors. Then t_i^7=0
and J^19=0. For d in {1,2}, Φ_d(x) denotes the coefficient vector
of [x]=∏_i(1+t_i)^(x_i) through total degree d; its ambient dimension
is 4 or 10, respectively. Thus a representation of Φ_d(v) by
labelled occurrences in a block gives a linear combination F of
their group-algebra basis elements with F−[v]∈J^(d+1).
The symbol [0] is the group identity 1; its coefficient refers to
the **group-element basis**, not the augmentation.

Assume S has length 79 with no zero-sum of lengths 1–9. In
particular S has no occurrence of 0. Every affine plane not
containing 0 holds at most 24 occurrences of S: translate the plane
to F₇² and use Reiher's s(C₇²) ≤ 25. A 7-term zero-sum in the
translated plane still sums to 0 in S.

Extract two disjoint blocks C₁,C₂ of at most four occurrences each
whose Φ₁-vectors span Φ₁(0). If this fails, a linear separating
functional is 1 at Φ₁(0) and vanishes on the remaining Φ₁-vectors.
Its zero set in the group is an affine plane not containing 0
(or the empty set), but at least 75 terms remain. This is impossible.
Write G₁,G₂ for combinations representing 0 and let
Π=(1−G₁)(1−G₂)∈J⁴. Its [0] coefficient is 1: every nonconstant
term picks one or two distinct actual occurrences.

Let R be the remainder. If Φ₂(0) is in the span of Φ₂(R), extract a
quadratic block of size at most ten for Φ₂(0), then six more linear
blocks of size at most four for Φ₁(0). There are at least
79−8−10−5·4=41 terms left at any prospective linear failure, ruling
it out by the plane bound. Multiply Π by the corresponding one
quadratic and six linear factors 1−F. The product is in
J^(4+3+6·2)=J^19=0 but its [0] coefficient is 1, since a nonconstant
term uses between one and nine distinct actual occurrences. Contradiction.

## 2. Reserve and absorb

We may now assume Φ₂(0) is not in the span of Φ₂(R). Thus Φ₂(R)
has rank at most nine, and a separating functional cuts out a degree
≤2 quadric containing R, normalized to take value 1 at 0. By the
affine quadric dichotomy used in Eriksson's proof, its zero set has
at most 56 points or is contained in at most two affine planes
avoiding 0. In the second case R has at most 48 terms by Reiher.
Since |R|≥71, the first case must contain two separately labelled
copies of some nonzero a. Reserve those two copies.

From the unreserved remainder, try to peel five consecutive bases
for Φ₂, each containing at most nine actual terms, as long as the
current span contains Φ₂(a). Then try to peel six bases seeded with
the formal vector Φ₁(0), each with at most three actual terms,
as long as the augmented current span contains Φ₁(a).
Every basis is drawn from the then-current unreserved sequence,
possibly with the prescribed seed. Use a fresh formal zero for
each such block. Actual occurrences are disjoint.

There are three cases:

1. **All requests succeed.** Use five quadratic blocks, six linear
   blocks and two reserved singletons, all representing a. At most
   8+2+5·9+6·3=73 actual terms are used.

2. **Quadratic failure at request j (1≤j≤5).** The current Φ₂-span is
   now a proper subspace of span Φ₂(R), so it has dimension at most
   eight. Peel 7−j further full bases from the current remainders,
   for six quadratic bases in total. Build six linear bases seeded
   with Φ₁(0); seed two of them also with the two reserved copies of
   a. Because a≠0, the two features Φ₁(0), Φ₁(a) are independent,
   so at most 2+2+4·3=16 fresh terms suffice. Keep one actual final
   singleton b. Accounting including the first blocks and singleton:
   8+2+9(j−1)+8(7−j)+16+1=74+j≤79. Every previously peeled basis
   spans the appropriate feature of this b since b remained present
   at its step. Thus all thirteen blocks represent b.

3. **Linear failure at request t (1≤t≤6), after all five quadratic
   requests succeeded.** The current group vectors span a linear
   subspace of dimension at most two: their augmented Φ₁-span
   with Φ₁(0) does not contain Φ₁(a). On that plane Φ₂ has dimension
   at most six, and Φ₂(0) is still excluded from the current span,
   so the current Φ₂ rank is at most five. Peel one additional
   quadratic basis of size at most five and 7−t further linear
   zero-seeded bases, each using at most two actual terms. Keep
   one actual singleton b. With the two unused reserved terms
   charged conservatively, at most
   8+2+45+3(t−1)+5+2(7−t)+1=72+t≤78 terms are used.
   Again all thirteen blocks represent the final singleton b.

The stated totals include provision for all later blocks and the
final singleton, so all rank-bounded extraction steps have the
required unreserved terms. Earlier bases need only span the
features of their contemporaneous remainder, which contains b.

## 3. The coefficient contradiction

In every case let F₁,…,F₁₃ be the thirteen selected linear
combinations with common target c (either a or b). Six differences
F_i−[c] lie in J², all others lie in J³ or are zero (singletons).
At most six padded zeros occur in the thirteen blocks.

Put η_i=F_i−[c]. Expand the seventh elementary symmetric function:
the coefficient of [c]^(7−k)e_k(η) is binomial(13−k,7−k).
For 1≤k≤6 these coefficients vanish modulo 7; the k=0 coefficient
is 1 mod 7, and [c]^7=1. Hence e₇(F)−1=e₇(η)∈J^15, as each
product has at most six factors of degree two and every remaining
nonzero factor has degree at least three. It follows that
Πe₇(F)=Π since J^19=0.

But each group-element monomial of Πe₇(F) picks seven distinct block
slots plus at most two actual occurrences from C₁,C₂. Erasing the
at most six formal zeros leaves between one and nine distinct
actual occurrences. Its group sum cannot be 0, so the [0] coefficient
vanishes. This contradicts the [0] coefficient 1 of Π and proves the
new lemma.

## 4. From the local lemma to the uniform bound

Use the multiwise Davenport recurrence
D_(k+1)≤max(D_k+L,s_≤L−1), in the form proved by Freeze–Schmid
and reproduced in Eriksson's Lemma 2. Start with D₂(C₇³)≤29,
use L=10 and s_≤10≤39 to get D₃,…,D₆≤39,49,59,69. Then
use L=9 with the new lemma to get D₇≤78; two L=8 steps with
s_≤8≤87 give D₈≤86 and D₉≤94. Since 94+7≥97−1, stabilization
with L=7 gives D_k(C₇³)≤7k+31 for all k≥9, and the earlier
explicit values cover k≤8.

Write D(C_n³)≤3n−2+E_n. Prime powers have E=0, and inductive
peeling yields E_(pn)≤p E_n+c_p with
c_p=A(p)−2(p−1). For the six small primes 2,3,5,7,11,13 the
constants are now (1,2,8,19,37,45); only c₇ changes. If n has a
prime-power divisor Q≥17, Eriksson's uniform c_p/(p−1)≤107/25
still applies and gives E_n/(n−1)≤107/425<37/142.
Otherwise n divides 720720. The accompanying exact replay computes
all 239 cases by two distinct finite recursions. Their maximum
excess ratio is 37/142, uniquely at n=143. Thus
C₅₃≤3+37/142=463/142≈3.26056338028.
At n=77, E≤19, giving D(C₇₇³)≤248. These are bounds, not equality
claims for the actual Davenport constants.

## Replay and provenance

Run `python3 replay.py` (standard library). It checks the block
budgets and Lucas coefficients, the multiwise recurrence, the large
prime-power inequality, and every finite excess by both
prime-peeling DP and full order enumeration. Replacing c₇=19 by
20 recovers Eriksson's prior maximum 62/19 at n=77. The new
reserve-and-absorb argument is written above; the replay does not
constitute a Lean formalization of that lemma.

Credits: Eriksson's proof and all its original antecedents,
especially Olson, Freeze–Schmid, Bhowmik–Schlage-Puchta, Reiher,
Xiang, and Han–Zhang. OpenAI ChatGPT (Dot) assisted with the proof
extension and arithmetic checks. No third-party replay claimed.
