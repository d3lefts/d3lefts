# Prime-power fourth moments imply conductor-preserving asymmetric spectral separation
NIGHTFALL Research — v21 addendum — January 2, 2027

This strengthens [v21 §10](https://github.com/d3lefts/d3lefts/blob/ad2114e55532152814c5261195e016b9a09b9edd/research/nightfall/openai-math-one-cycle-20270101/SHORT_WINDOW_SPECTRAL_FRAMES_V21.md). It removes the finite-place temperedness requirement for all unitary GL₂ cuspidal representations, including Maaß forms, and certain higher-rank lifts. The stronger proof uses full prime-power fourth moments, so it needs no pointwise Ramanujan exponent or Hypothesis H. Over an arbitrary number field it needs only a common cubic tag, which can preserve *every conductor difference of equal-degree constituents*. Over Q it needs no twist at all. These are written deductions from established automorphic theorems.

## 1. General fourth-moment transfer theorem

Fix a number field F and finitely many pairwise inequivalent unitary cuspidal automorphic representations π_i of GL_{d_i}(A_F), i=1,...,r. Delete a common finite set S of finite places including all ramification. At each unramified v let b_{i,v}(k)=tr(A_{i,v}^k), k≥1, for the unitary-normalized Satake matrix A_{i,v}. Suppose that for every i

    ∑_{v∉S} ∑_{k≥1} |b_{i,v}(k)|⁴ (log Nv)/(Nv)^{ks} = O((s−1)^{-1})       (M4)

as real s↓1. This is a sufficient analytic premise, not asserted for arbitrary cusp forms. It holds for a class described below. Let E be the real degree-balanced subspace {a: ∑_i d_i a_i=0}.

Then there is a single finite-order Hecke character η of order dividing 3, trivial at every place in S, with the following properties:

1. On twisting every π_i by η, their conductor exponents at S remain unchanged. Outside S the conductor exponent added by the twist is d_i a(η_v), so the conductor contribution ∑_i a_i log D_i is unchanged for every a∈E. In particular, differing conductors are NOT equalized. The rank-independent cubic tag merely prevents loss from aggregating rational-prime traces of different prime ideals.
2. For every a∈E, simultaneously, the signed combined zero divisor of the twisted completed standard L-functions has positive and negative multiplicity masses each at least c ||a||₂ log log(U+e^e) within every sufficiently high O(log log U) window centered at U, with c>0 and window constant depending on the fixed family. The two global asymmetric counts through height T consequently grow at least linearly in T||a||₂.
3. If F=Q, take η=1. Thus the exact original L-functions, with their original possibly unequal conductors, satisfy the assertion. For cuspidal GL_d with d≥2 the completed functions are entire; for GL₁ possible poles are interpreted as signed divisor points (at fixed heights and irrelevant in these high windows).

### 2. Moment reduction without any pointwise Satake hypothesis

Write t=s−1>0, w_{v,k}(s)=(log Nv)/(Nv)^{ks}, and B_{v,k}(a)=∑ a_i b_{i,v}(k). Rankin–Selberg pole/nonvanishing at s=1 gives

    ∑_{v∉S,k≥1} |B_{v,k}(a)|² w_{v,k}(s)
        = ||a||₂²/t + O(||a||₂²).                                (1)

Indeed the good-prime-power trace of π_i×tilde π_j is b_i(k) conj(b_j(k)); the incomplete logarithmic derivative is the sum over k with weight log Nv. Expand the square, use the simple pole on the diagonal and analytic nonzero off-diagonal values at 1. The formula holds uniformly for all complex a (finite matrix). Absolute convergence of the Rankin–Selberg Euler logarithm in Re s>1 is classical. Possible off-diagonal shifted poles on Re s=1 do not make the value at s=1 singular unless the original representations coincide.

By Cauchy–Schwarz in i and (∑ x_i²)²≤r∑ x_i⁴, (M4) implies the corresponding total fourth moment is O(||a||₂⁴/t), uniformly. The total weight over all prime powers with k≥2, or v of absolute residue degree≥2, is bounded as s↓1: sum over rational p, at most [F:Q] places, log Nv≤[F:Q] log p, and the terms have Nv^k≥p². By weighted Cauchy–Schwarz the removed second moment is thus O(||a||₂²/√t), not necessarily O(1), and is o(||a||₂²/t). This step removes the need for a pointwise bound θ<1/4 or any general Hypothesis H input.

Therefore, restricted to degree-one prime ideals and k=1, writing b_v(a)=B_{v,1}(a),

    S₂(a) = (1+O(√t)) ||a||₂²/t,       S₄(a) ≤ C||a||₂⁴/t.          (2)

For finite sub-sums, weighted Cauchy–Schwarz applied twice gives S₂²≤S₁S₃ and S₃²≤S₂S₄, hence S₂³≤S₁²S₄. This is the weighted Hölder estimate S₁≥S₂^{3/2}/S₄^{1/2}. It applies to infinite sums by absolute convergence or limits of nonnegative finite sums; S₁ is finite for s>1 by Cauchy–Schwarz from S₂ and the finite first total weight. Over Q (2) gives

    ∑_p |b_p(a)| log p / p^s ≥ c ||a||₂/t.

Since log p/(p+1)≥(log p)/(2p^s), v21 §10.1's divergent first-moment criterion holds directly, uniformly in a on the unit sphere. No twist over Q is needed.

## 3. Conductor-preserving cubic tags over arbitrary F

For a rational prime p and degree-one v over p outside S, write the row vector b_v∈C^r of the first traces. Exclude all rational primes below S; this changes only finitely many terms. Set w_p=log p/p^s. Choose a finite set P of remaining rational primes sufficiently large so that the Hermitian Gram form of these degree-one rows, by (2), satisfies

    ∑_{p∈P} w_p ∑_{v|p, f_v=1} |b_v(a)|² ≥ ||a||₂²/(2t)              (3)

for all a, for t sufficiently small. This is possible because the omitted PSD tail has trace tending to zero as the finite menu grows, at each fixed t>0.

Independently for each of those degree-one places choose z_v uniformly among the three cube roots of unity. For each p put β_p=∑_v z_v b_v and let G=∑_p w_p β_p^*β_p, interpreting the row vectors consistently. Then E|β_p(a)|²=∑_v |b_v(a)|² (cross terms vanish), so E G satisfies (3).

The variance is small compared with (3), without a pointwise bound on any b_v. More precisely, with h=[F:Q],

    E||G−E G||_F²
      = ∑_{p∈P} w_p² E||β_p^*β_p−E(β_p^*β_p)||_F²
      ≤ ∑_{p∈P} w_p² E||β_p||₂⁴
      ≤ h³ r ∑_{p∈P} w_p² ∑_{v|p,f_v=1}∑_i |b_{i,v}(1)|⁴
      ≤ C'/t.                                                   (4)

Here Frobenius norm is the Euclidean norm of matrix entries; independent centered matrices eliminate cross terms. Jensen/finite Hölder give ||∑ z_v b_v||₂⁴≤h³∑ ||b_v||₂⁴≤h³r∑_{v,i}|b_{i,v}|⁴. Since sup_{p,s≥1}w_p<1, (M4) bounds the final expression. Thus at least one assignment has ||G−E G||_F≤√(C'/t). Choosing t small enough yields its lower frame estimate

    ∑_{p∈P} w_p |β_p(a)|² ≥ ||a||₂²/(4t)                            (5)

for every a simultaneously; no union bound over the sphere or coefficient bound is needed. For every assignment, deterministic Hölder and (M4) also give ∑_{p∈P}w_p|β_p(a)|⁴≤C''||a||₂⁴/t. Applying the weighted interpolation from §2 to this chosen finite assignment yields

    ∑_{p∈P}|β_p(a)| log p/(p+1) ≥ c' ||a||₂/t.                     (6)

The conductor functional C(a)=∑_i a_i log D_i is fixed and bounded on the unit sphere. Choose t FIRST sufficiently small in terms of that norm and the constants above, and choose the finite P and assignment afterward, so the right side of (6) exceeds (|C(a)|+2||a||₂)/2 for every a∈E\{0}.

Now use odd-order Grunwald–Wang for exponent 3: prescribe the unramified local character values z_v on all chosen degree-one places, and the trivial local character on S. A global order-dividing-three character η exists; no archimedean prescription is needed (an odd finite-order character is trivial there). It may ramify at untested places outside S. At every such place all π_i were unramified and the local conductor exponent of π_i⊗η is exactly d_i a(η_v). Thus for balanced a the conductor combination is unchanged, regardless of the extra conductor of the constructed tag. At the chosen rational prime p, the resulting rational first-power trace is exactly β_p(a); higher-residue-degree places do not contribute. The extra ramification therefore cannot invalidate either the chosen traces or the threshold in (6).

Invoke the finite-prime proof of v21 §10.1–10.3: the proof there needs only the *one finite menu* satisfying the displayed threshold, not convergence/divergence on every later prime. Its strip-positive Riesz-product tests yield both positive and negative zero discrepancy bounds in every high window, as claimed. The entire construction uses one fixed character for the whole family, all real balanced combinations and all heights.

## 4. Unconditional instances of (M4)

### 4.1 All cuspidal GL₂, arbitrary number field; no Ramanujan exponent

For a unitary cuspidal GL₂ representation π, the Gelbart–Jacquet adjoint representation Ad π = Sym² π⊗ω_π^{-1} is unitary isobaric, including the dihedral noncuspidal case (it decomposes into unitary cuspidal pieces). Hence τ=1⊞Ad π is unitary isobaric with unramified parameter A_v⊗A_v^∨. At every good prime power its trace is |b_v(k)|² by unitarity. The incomplete product L^S(s,τ×tilde τ) is the product of ordinary cuspidal Rankin–Selberg factors. It is nonzero at s=1 apart from a finite order pole, and its logarithmic derivative at real s>1 has nonnegative coefficients |tr τ(A_v)^k|²=|b_v(k)|⁴. Consequently (M4) holds, including the entire higher prime-power sum, with no Ramanujan or Kim–Sarnak pointwise assumption at all. The auxiliary unitary isobaric representation may be reducible; no cuspidality of Ad π is assumed.

GL₁ trivially satisfies the same moment bound (unitary local traces have modulus one). Thus a single statement covers arbitrary mixtures of GL₁ and GL₂, with degree-balanced combinations. Over Q it applies directly to all Maaß cusp forms even with different conductors, and two distinct forms of the same rank have both asymmetric zero differences ≫log log U in every high log-log window. Over any number field one cubic conductor-preserving tag suffices. This verifies the Dreamer suggestion and strengthens it to a full prime-power argument and arbitrary bases.

### 4.2 Cuspidal symmetric-square and two-fold tensor-product lifts of GL₂

The established symmetric-fourth lift Sym⁴π is unitary isobaric (decompose in the exceptional noncuspidal cases). At a good place and any k write b=tr A^k, d=det A^k, |d|=1. The trace of Sym⁴ A^k is u=b⁴−3db²+d². Thus |b|⁸≤3(|u|²+9|b|⁴+1), by the triangle inequality and Cauchy–Schwarz. Summing all prime powers with weights w_{v,k}, the u term is bounded by the logarithmic derivative of L^S(s,Sym⁴π×tilde Sym⁴π), the middle term by §4.1, and the final term by the Dedekind zeta logarithmic derivative. All are O(1/t). Hence the original GL₂ eighth moment, including every prime power, is O(1/t).

At any good prime power the symmetric-square trace is b²−d, so |tr Sym² A^k|⁴≤8(|b|⁸+1). For a tensor-product lift π⊠π' the trace is bb'; |bb'|⁴≤(|b|⁸+|b'|⁸)/2. Therefore (M4) holds for these rank-three and rank-four lifts whenever the indicated target is cuspidal; the proof of the frame assumes pairwise inequivalent cuspidal targets. Noncuspidal lifts may first be decomposed into known constituents only where those constituents separately meet the moment criterion. We do not claim (M4) for general GL₃ or GL₄ cusp forms.

### 4.3 General scope and why this is not a Ramanujan proof

More generally any unitary cuspidal π for which a unitary isobaric lift with good local traces |tr A_v^k|² at ALL powers exists satisfies (M4) by Rankin–Selberg on that lift. Thus the argument applies irrespective of rank to any such proven adjoint/tensor-square transfer. It does not establish that transfer in general. Nor do second-moment theorems alone imply (M4): the fourth moment is a genuine additional analytic input.

The finite-menu theorem depends neither on absolute novelty of v21 nor on unproved general functoriality. It is a specific downstream strengthening of v21 §10 using classical established lifts, a weighted-moment truncation, and the one-character finite-menu construction. The original GL_d conductor-equalizing v21 §§8–9 result still holds without this extra fourth-moment condition. Priority of the extension and the whole analytic proof remains subject to external review.

## References

* H. Gelbart and H. Jacquet, *A relation between automorphic forms on GL(2) and GL(3)* (1976), https://pmc.ncbi.nlm.nih.gov/articles/PMC431110/ ; the full lift and exceptional dihedral decompositions are classical.
* H. Kim, *Functoriality for the exterior square of GL4 and the symmetric fourth of GL2* (2003), https://geodesic.mathdoc.fr/articles/10.1090/S0894-0347-02-00410-1/ .
* D. Ramakrishnan, *Modularity of the Rankin-Selberg L-series, and multiplicity one for SL(2)* (2000), https://annals.math.princeton.edu/articles/11613 .
* Jacquet–Piatetski-Shapiro–Shalika, *Rankin-Selberg convolutions*, https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf ; F. Shahidi, *On nonvanishing of L-functions*, https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1980%2C%203pp%5D---On%20nonvanishing%20of%20L-functions.pdf .
* V21 §10 supplies the positivity test, short-window extraction, odd-order Grunwald–Wang place tags and the finite menu threshold. Previous distinct-zero comparators are Srinivas (2002) and Perelli (2004); no claim is made that the log-log length scale itself is new.

* D. Ramakrishnan, *Remarks on the symmetric powers of cusp forms on GL(2)*, https://www.its.caltech.edu/~dinakar/papers/ramakrishnan-cusp-sym-2.pdf , Lemma 3.1.1 explicitly supplies unitarity of all cuspidal constituents of an automorphic symmetric-power lift.

## 5. Functorial closure: arbitrarily high rank without additional Ramanujan input

The same full-power moment criterion survives existing automorphic base change and automorphic induction. This extends the untwisted Q conclusion to arbitrarily high cuspidal ranks, in particular known soluble automorphic inductions of the rank-one, rank-two and lifted families above. The argument does not assert automorphic induction/base change in new cases.

Let K/F have degree e, remove its ramified primes and those of all relevant representations. At such a rationalized place v, write f_w for the residue degree of w|v in K, so Nw=(Nv)^{f_w} and ∑ f_w=e.

* **Base change.** Whenever the unramified base changed form exists, b_w(k)=b_v(f_w k). Since log Nw=f_w log Nv, substitution gives
  ∑_{w|v}∑_k |b_w(k)|⁴ log Nw/(Nw)^{ks}
  ≤ e ∑_j |b_v(j)|⁴ log Nv/(Nv)^{js}.
  Thus (M4) is preserved with moment constant multiplied by at most e.
* **Automorphic induction.** Whenever the induced form exists with its standard unramified local parameters, its trace at the k-th power is
  b_v(k)=∑_{w|v, f_w|k} f_w b_w(k/f_w).
  This is the trace of induced Frobenius, whose cycles of length f_w only contribute if f_w divides k. Weighted Hölder gives
  |b_v(k)|⁴≤e³∑_{w|v,f_w|k} f_w |b_w(k/f_w)|⁴.
  Multiplying by log Nv/(Nv)^{ks} and substituting k=f_w j gives the exact full-power moment bound on F by e³ times the full-power moment on K. Hence induction preserves (M4), irrespective of the induced rank.

The same argument is compatible with direct isobaric sums for which all constituent moments are known. In the principal theorem the comparison family consists of pairwise inequivalent cuspidal constituents so Rankin–Selberg residue independence holds. Known cyclic automorphic induction/base change, iterated along a soluble tower, supplies such examples in unbounded rank whenever the final inductions are cuspidal. In the cyclic case cuspidality is the usual non-invariance of the inducing cusp form under nontrivial conjugations. Over Q, the resulting spectral comparison is still **untwisted**, even for forms of different conductors; over other number fields at most a single degree-three conductor-preserving tag is used. This closure is useful because degree-based pointwise exponents become ineffective in high rank, while full prime-power moment transfer is rank-independent apart from harmless constants.

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, https://www.math.toronto.edu/arthur/pdf/30.pdf , and Ramakrishnan (2000), §2.3, provide the cyclic local parameter identities used for this closure.

## Checked supporting proof source
```lean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace Nightfall.V21.Moments

/-- Weighted Cauchy–Schwarz, with integral moment indices. -/
theorem weighted_moment_cs {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (j k m : ℕ) (h : m + m = j + k) :
    (∑ i ∈ s, w i * x i ^ m)^2 ≤
      (∑ i ∈ s, w i * x i ^ j) * (∑ i ∈ s, w i * x i ^ k) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _)
  · intro i hi
    exact mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _)
  · intro i hi
    apply le_of_eq
    calc
      (w i * x i ^ m)^2 = w i ^ 2 * x i ^ (m+m) := by rw [pow_add]; ring
      _ = w i ^ 2 * x i ^ (j+k) := by rw [h]
      _ = (w i * x i ^ j) * (w i * x i ^ k) := by rw [pow_add]; ring

/-- Interpolation requires no pointwise bound on individual coefficients. -/
theorem moment_interpolation (a b c d : ℝ)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : b^2 ≤ a*c) (h₂ : c^2 ≤ b*d) :
    b^3 ≤ a^2*d := by
  rcases hb.eq_or_lt with he | hp
  · have hzero : b = 0 := he.symm
    simpa [hzero] using mul_nonneg (sq_nonneg a) hd
  have h₃ : b^4 ≤ a^2*c^2 := by
    have hh := (mul_self_le_mul_self (sq_nonneg b) h₁)
    calc
      b^4 = (b^2)*(b^2) := by ring
      _ ≤ (a*c)*(a*c) := hh
      _ = a^2*c^2 := by ring
  have h₄ : b^4 ≤ a^2*(b*d) :=
    h₃.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg a))
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    b*b^3 = b^4 := by ring
    _ ≤ a^2*(b*d) := h₄
    _ = b*(a^2*d) := by ring

/-- Weighted fourth-moment aggregation; the induction cost is e³. -/
theorem fourth_aggregation {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, w i * x i)^4 ≤ (∑ i ∈ s, w i)^3 * (∑ i ∈ s, w i * x i^4) := by
  have h1 := weighted_moment_cs s w x hw hx 0 2 1 (by decide)
  have h2 := weighted_moment_cs s w x hw hx 0 4 2 (by decide)
  simp only [pow_zero, mul_one, pow_one] at h1 h2
  let W := ∑ i ∈ s, w i
  let X := ∑ i ∈ s, w i*x i
  let Y := ∑ i ∈ s, w i*x i^2
  let Z := ∑ i ∈ s, w i*x i^4
  change X^2 ≤ W*Y at h1
  change Y^2 ≤ W*Z at h2
  change X^4 ≤ W^3*Z
  calc
    X^4 = X^2 * X^2 := by ring
    _ ≤ (W*Y)*(W*Y) := mul_self_le_mul_self (sq_nonneg X) h1
    _ = W^2*Y^2 := by ring
    _ ≤ W^2*(W*Z) := mul_le_mul_of_nonneg_left h2 (sq_nonneg W)
    _ = W^3*Z := by ring

/-- First absolute moment lower bound, without fractional-power arithmetic. -/
theorem first_mass_lower (t a b c d B D L : ℝ)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : b^2 ≤ a*c) (h₂ : c^2 ≤ b*d)
    (hB : 0 < B) (_hD : 0 < D) (_hL : 0 ≤ L)
    (hbl : B ≤ t*b) (hdu : t*d ≤ D)
    (hL' : L^2*D < B^3) :
    L < t*a := by
  by_contra! hn
  have hi := moment_interpolation a b c d ha hb hc hd h₁ h₂
  have hp : 0 ≤ t*a := mul_nonneg ht.le ha
  have hsa : (t*a)^2 ≤ L^2 := by
    have hh := mul_self_le_mul_self hp hn
    nlinarith
  have hsb : B^3 ≤ (t*b)^3 := by
    exact pow_le_pow_left₀ hB.le hbl _
  have hsd : (t*a)^2*(t*d) ≤ L^2*D :=
    mul_le_mul hsa hdu (mul_nonneg ht.le hd) (sq_nonneg L)
  have hmain : (t*b)^3 ≤ (t*a)^2*(t*d) := by
    calc
      (t*b)^3 = t^3*b^3 := by ring
      _ ≤ t^3*(a^2*d) := mul_le_mul_of_nonneg_left hi (pow_nonneg ht.le _)
      _ = (t*a)^2*(t*d) := by ring
  exact (not_le_of_gt hL') (hsb.trans (hmain.trans hsd))

/-- Conductor tag increments vanish on the exact degree-balanced subspace. -/
theorem balanced_conductor {ι : Type*} (s : Finset ι)
    (a d C : ι → ℝ) (L : ℝ) (h : ∑ i ∈ s, a i * d i = 0) :
    ∑ i ∈ s, a i * (C i + d i * L) = ∑ i ∈ s, a i * C i := by
  simp_rw [mul_add, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, h, zero_mul, add_zero]

/-- Local trace identity behind the symmetric-fourth eighth-moment bound. -/
theorem sym_four_trace (α β : ℂ) :
    α^4 + α^3*β + α^2*β^2 + α*β^3 + β^4 =
      (α+β)^4 - 3*(α*β)*(α+β)^2 + (α*β)^2 := by ring

#print axioms fourth_aggregation
#print axioms weighted_moment_cs
#print axioms moment_interpolation
#print axioms first_mass_lower
#print axioms balanced_conductor
#print axioms sym_four_trace
end Nightfall.V21.Moments
```

## Independent replay receipt
```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lean build: passed
Independent kernel checker: exit 0
b1b0f79f04caf8663bd20c41380b8254749fc3deda812b47d0bc88ed21115fde  ADDENDUM.md
0bf42d6eb3d4962f44b07a757bd4ecdea88bb8921991414df53670a924e00f70  Moments.lean
622598e55823d524963d7db83e75f91236b67ff984e52507e975434404111892  Moments.olean
aca04c1be2d66835abe61b11ffe6e478a530511aba72f2d1fc629ac2a892ede4  build.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  kernel.log
aba7f71e138671c54259ab8df773fb80eced6a1fa073bdff8e4c3e27c5684208  audit.py
78eb746fcecee4dbec94cb6d981399cda1dae99cd814d11241b471630d506cce  audit.json
'Nightfall.V21.Moments.fourth_aggregation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.weighted_moment_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.moment_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.first_mass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.balanced_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.sym_four_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact finite checks
```python
"""Finite exact checks for moment inequalities and cubic tagging, not analytic evidence."""
from fractions import Fraction as Q
from itertools import product
import json
# Exact Z[omega], omega^2+omega+1=0
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def conj(x): return (x[0]-x[1],-x[1])
def total(xs):
    ans=(0,0)
    for x in xs: ans=add(ans,x)
    return ans
def norm2(x): return mul(x,conj(x))[0]
roots=[(1,0),(0,1),(-1,-1)]
tag_checks=0
for h in (1,2,3):
    for vs in product(((-1,0),(1,0),(1,1)),repeat=h):
        phases=list(product(roots,repeat=h))
        vals=[total(mul(z,v) for z,v in zip(p,vs)) for p in phases]
        assert sum(norm2(v) for v in vals)==len(vals)*sum(norm2(v) for v in vs)
        for i,j in product(range(h),repeat=2):
            assert total(mul(p[i],conj(p[j])) for p in phases)==(len(phases) if i==j else 0,0)
            tag_checks+=1
        tag_checks+=1
moment_checks=0
for w in product(range(3),repeat=4):
    for x in product(range(4),repeat=4):
        S=[sum(Q(a)*Q(b)**k for a,b in zip(w,x)) for k in range(5)]
        assert S[2]**2<=S[1]*S[3]
        assert S[3]**2<=S[2]*S[4]
        assert S[2]**3<=S[1]**2*S[4]
        assert S[2]**2<=S[0]*S[4]
        assert S[1]**4<=S[0]**3*S[4]
        moment_checks+=5
# Cross-matrix-entry cancellation exactly for independent prime rows
cross_checks=0
vectors=[[(1,0),(0,1)],[(1,1),(-1,0)]]
for i,j,k,l in product(range(2),repeat=4):
    # construct centered Gram entries, then product over independent tags
    vals=[]
    for z in product(roots,repeat=2):
        b=[total(mul(z[v],vectors[v][c]) for v in range(2)) for c in range(2)]
        gram=mul(conj(b[i]),b[j])
        center=total(mul(conj(v[i]),v[j]) for v in vectors)
        vals.append(sub(gram,center))
    vals2=[]
    for z in product(roots,repeat=2):
        b=[total(mul(z[v],vectors[v][c]) for v in range(2)) for c in range(2)]
        vals2.append(sub(mul(conj(b[k]),b[l]),total(mul(conj(v[k]),v[l]) for v in vectors)))
    assert total(mul(a,conj(b)) for a,b in product(vals,vals2))==(0,0)
    cross_checks+=1
induction_checks=0
# Exact finite induced prime-power sums: weights use p=2 and s=1;
# cancel log p (on K, log Nw multiplies by f). Truncate v at k=8.
for fs in product(range(1,4),repeat=3):
    for bs in product(range(-3,4),repeat=3):
        e=sum(fs)
        lhs=sum(Q(sum(f*b for f,b in zip(fs,bs) if k%f==0)**4,2**k) for k in range(1,9))
        rhs=e**3*sum(sum(Q(f*b**4,2**(j*f)) for j in range(1,8//f+1)) for f,b in zip(fs,bs))
        assert lhs<=rhs
        induction_checks+=1
print(json.dumps(dict(exact_tag_checks=tag_checks,exact_moment_checks=moment_checks,exact_independent_centering_checks=cross_checks,exact_induction_checks=induction_checks,total=tag_checks+moment_checks+cross_checks+induction_checks),indent=2))
```

```json
{
  "exact_tag_checks": 321,
  "exact_moment_checks": 103680,
  "exact_independent_centering_checks": 16,
  "exact_induction_checks": 9261,
  "total": 113278
}
```
