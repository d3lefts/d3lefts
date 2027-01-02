# NIGHTFALL v21 — Native analytic kernel certification checkpoint
January 2, 2027 UTC. Source pin: Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 (the GLN native Mathlib pin). Original v21 and addendum preserved verbatim from their repository commits.

**Status: substantial partial formalization, NOT end-to-end certification of the full unconditional Artin/automorphic number-theory claims.** All 81 named theorem endpoints are exact Lean statements with only the three standard axioms. Of these, 64 are new, beyond the original 17. The certificates now contain actual analytic functions, Lebesgue integrals, infinite sums, and Mathlib's native meromorphic divisors, not exclusively finite proxy calculations. Analytic/class-field statements are not silently introduced as axioms. The unclosed hypotheses listed below are explicit mathematical arguments in the original research notes, not Lean-certified dependencies.

## Theorem-to-manuscript correspondence

| Original section | Kernel-certified component | Remaining dependency |
|---|---|---|
| v21 §§1,4–5,8 | Actual finite compact complex meromorphic-divisor window, global convergent formula truncation, inverse-width leverage giving the frame, integer decoding uniqueness, exact product-divisor law | Build the global explicit-formula estimates for specified standard completed L-functions; prove separating Euler rows and the long-to-short-window calibration uniformly. |
| v21 §3 | Box bilateral Laplace transform and off-line exponential/reciprocal-frequency bound; exact sinc modulation integral; Plancherel L1 identity for smooth self-convolution and exponential tilt energy inequality | Construct the height-dependent compact filter with the claimed regularity, n-fold convolution and normalization; connect all its Fourier bounds, especially the full high-frequency tail, to a single test family. The Plancherel certificate uses smooth Schwartz half-filters; the exact finite-regularity B-spline version remains unformalized. |
| v21 §4 | Infinite geometric and arithmetico-geometric tail bound, summed nonnegative shell majorant, log-log exponential limit | Establish actual zero count and gamma estimates and the covering by shells uniformly for the L-functions in the theorem. |
| v21 §9 | Actual reciprocal-cosine kernel, off-line positivity, exponential pointwise majorant, integral inverse-width bound, central inverse-width lower bound and integrability (no extra integrability assumption for averaged kernel) | Derive the explicit contour formula for the averaged kernel, cancellation of leading gamma terms, and the integrated exponential tail in the actual zero calculation. |
| v21 §10.1–3 | Compactness picks one finite menu for every vector in a compact coefficient set; actual Riesz products nonnegative and bounded; Hadamard three-lines transfers exact boundary positivity and upper bound to strip; Hermitian reflection and cosh cancellation for actual Lebesgue transforms; native meromorphic two-phase formula-to-asymmetric-zero transfer with separate globally summable formula and tail inputs | Prove Fourier identity for sech and the finite translated sinc/Riesz sum, including exact prime-power frequency isolation; establish the analytic regularity and boundary identities for the concrete Riesz transform; complete its half-strip exponential-tail bound; derive exact two-phase global formula and gamma/conductor estimates. |
| Addendum §§1–2 | Actual infinite weighted second/fourth moment Cauchy–Schwarz, interpolation, scaled first-moment lower threshold, proper-power omission bound, exact real prime weights and finite-menu conductor threshold. Joined endpoint asymmetric_from_moment_menu derives both genuine meromorphic-divisor counts from actual prime-weight moments and explicit global formula/tail hypotheses. | Discharge the incomplete Rankin–Selberg pole/nonvanishing inputs and fourth moments for the named classical cuspidal representations; pass from infinite moment estimates to the uniformly good finite menu. |
| Addendum §3 | Original finite conductor-tag and moment identities; compact finite-menu proof now included | Simultaneous cubic phase random Gram variance and global order-three Hecke character matching at all chosen places; link native conductor exponent increments to ordinary automorphic conductors. |
| Addendum §§4–5 | Original symmetric fourth polynomial identity and fourth aggregation; actual infinite interpolation | Formalize established Gelbart–Jacquet, symmetric-fourth, tensor-product, base-change and automorphic-induction theorem statements and their exact unramified Satake identities, then connect them to full prime-power infinite sums. |
| v21 §§2,6,8,10.4 | Actual meromorphic endpoint applies when explicit formulas and finite prime signal are supplied | Classical Brauer induction, Chebotarev, odd-order Grunwald–Wang, Dedekind and Artin completion/functional equation; final uniform tiling to global T-scale counting. |

## Principal exact theorem endpoints
- Nightfall.V21.Native.frame_from_global
- Nightfall.V21.Native.actual_window_decoder_unique
- Nightfall.V21.Native.asymmetric_from_global
- Nightfall.V21.Native.asymmetric_from_moment_menu
- Nightfall.V21.Native.product_window_divisor
- Nightfall.V21.Native.averagedCos_central_lower
- Nightfall.V21.Native.riesz_strip_bounds
- Nightfall.V21.Native.sech_boundary_cancellation
- Nightfall.V21.Native.tilted_convolution_L1
- Nightfall.V21.Native.dyadic_shell_tail_bound
- Nightfall.V21.Native.uniform_finite_menu
- Nightfall.V21.Moments.infinite_moment_interpolation

See ENDPOINTS.tsv for all declarations and Audit.lean for the exhaustive axiom audit.

## Native-library investigation
At GLN commit 9924a353b78b2920c20fdf585ae0e302d6206451:
- GaussianModel/Foundations/Zeros/RiemannZeta/PrimeCounting.lean defines Zeta.Obeys with an exact explicit formula for smooth compactly supported real positive-time tests and real-indexed natural multiplicity profiles.
- GaussianModel/Foundations/SlidingFunctions/Consequences/ZeroCount.lean proves count_le for those profiles.
- GaussianModel/Corollaries/Primes/ExplicitFormula.lean provides model character formula bridges.
- GaussianModel/SteinbergForms/ArithmeticGroups/GrunwaldWang/Global.lean contains power/local-global results; the exact classical odd-order Hecke-character prescription used in v21 is not yet matched to a checked theorem in this package.
- Mathlib's NumberTheory/NumberField/DedekindZeta.lean defines the Dirichlet series and establishes the class number residue. This does not itself supply the global completed meromorphic function and explicit formula used in v21.
These are concrete candidates for discharging hypotheses, not a claim that this package imports GLN's model proofs or has established classical theorem correspondence. No GLN repository was modified. A small source cone still imports umbrella Mathlib; the present certificate uses the exact native Mathlib pin but not a compiled GLN import cone.

## Replay
Use REPLAY.sh with the original Lean compiler and built pinned Mathlib checkout. Dependencies are intentionally not vendored. See the individual build logs, independent kernel logs and full Audit output. No source placeholders or nonstandard axioms are accepted. The original mathematical notes' further written claims are not implied by the successful Lean replay until the open dependencies above are discharged.


## Verification receipt
```json
{
  "source_module_builds": 14,
  "independent_module_replays": 15,
  "theorem_endpoints": 81,
  "new_endpoints": 64,
  "axiom_audits": 81,
  "nonstandard_axioms": 0,
  "full_classical_analytic_end_to_end": false,
  "toolchain": [
    "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)",
    "d13f23b723b8a846827a245b89c10fc7d3f11612",
    "9924a353b78b2920c20fdf585ae0e302d6206451"
  ],
  "kernel_logs_empty": true
}
```


## Full axiom audit
```text
'Nightfall.V21.paired_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.one_row_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.weighted_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.frame_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.half_distance_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_sided_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.paired_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.reciprocal_re_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_sided_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.prime_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.two_phase_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.weighted_moment_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.moment_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.fourth_aggregation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.first_mass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.balanced_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.sym_four_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.region_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.finite_window_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.mem_window_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.window_in_region' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.positiveMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.negativeMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.mass_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.probe_le_positiveMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.probe_ge_negativeMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.two_phase_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.meromorphic_asymmetric_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.reciprocal_cos_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.local_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.truncate_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.globalCombination_eq_on_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.asymmetric_from_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.cos_re_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.cos_half_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.cosh_exp_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.cos_half_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.reciprocal_cos_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.averagedCos_re_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.strip_re_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.infinite_weighted_moment_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.infinite_moment_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.infinite_first_mass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Moments.infinite_omitted_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.product_window_divisor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.window_decoder_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.prime_weight_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.prime_menu_from_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.globalComplexCombination_eq_on_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.truncate_complex_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.frame_from_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.integer_combination_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.actual_window_decoder_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.asymmetric_from_moment_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.integrable_exp_abs_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.integral_exp_abs_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.shifted_exp_abs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.averagedCos_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.loglog_tail_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.reciprocal_cos_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.average_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.reciprocal_cos_uniform_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.averagedCos_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.averagedCos_central_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszProduct_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.riesz_strip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.transform_conj_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.transform_re_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.cosh_transform_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.sech_boundary_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.boxLaplace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.boxLaplace_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.sinc_average_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.dyadic_tail_constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.schwartz_convolution_fourier_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.tilted_schwartz_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.tilted_convolution_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.dyadic_shell_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.normalized_loglog_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.uniform_finite_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.uniform_menu_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## Frame.lean
```lean
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Nightfall.V21

/-- Two marked rows isolate the chosen Frobenius class. -/
theorem paired_coefficient (a b ξ : ℂ) :
    (a + b) - (a + ξ * b) = (1 - ξ) * b := by ring

/-- A difference outside a submodule forces one of the candidate rows outside. -/
theorem one_row_outside {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (u v : V) (h : u - v ∉ S) :
    u ∉ S ∨ v ∉ S := by
  by_contra hn
  push Not at hn
  exact h (S.sub_mem hn.1 hn.2)

/-- A finite weighted spectral statistic has inverse-width leverage. -/
theorem weighted_mass_bound {ι : Type*} (s : Finset ι)
    (a w : ι → ℂ) (D H : ℝ) (_hH : 0 < H)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ D / H) :
    ‖∑ i ∈ s, a i * w i‖ ≤ D / H * ∑ i ∈ s, ‖a i‖ := by
  calc
    ‖∑ i ∈ s, a i * w i‖ ≤ ∑ i ∈ s, ‖a i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (D / H) * ‖a i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, mul_comm ‖a i‖]
      exact mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)
    _ = D / H * ∑ i ∈ s, ‖a i‖ := by rw [Finset.mul_sum]

/-- A measured lower norm bound plus inverse-width leverage gives the frame. -/
theorem frame_mass (H D σ x m : ℝ) (hH : 0 < H) (hD : 0 < D)
    (h : σ * x ≤ D / H * m) :
    (σ / D) * H * x ≤ m := by
  have hm : σ * x * H ≤ D * m := by
    have hh := mul_le_mul_of_nonneg_right h hH.le
    calc
      σ * x * H ≤ D / H * m * H := hh
      _ = D * m := by field_simp
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    D * ((σ / D) * H * x) = σ * x * H := by field_simp
    _ ≤ D * m := hm

/-- Half-distance uniqueness for any norm, with no bound on codewords. -/
theorem half_distance_unique {E : Type*} [SeminormedAddCommGroup E]
    (x y z : E) (d : ℝ) (hxy : d ≤ ‖x - y‖)
    (hx : ‖x - z‖ < d / 2) (hy : ‖z - y‖ < d / 2) : False := by
  have h : x - y = (x - z) + (z - y) := by abel
  have ht := norm_add_le (x - z) (z - y)
  rw [← h] at ht
  linarith

/-- Positive and negative mass both inherit a linear bound if net mass is small. -/
theorem two_sided_mass (p n L : ℝ)
    (hT : L ≤ p + n) (hnet₁ : p - n ≤ L / 2)
    (hnet₂ : n - p ≤ L / 2) : L / 4 ≤ p ∧ L / 4 ≤ n := by
  constructor <;> linarith

/-- For a rowwise error, the magnitude of the desired class cannot disappear. -/
theorem paired_frame (u v u' v' b ξ : ℂ) (e M : ℝ)
    (hb : u - v = (1 - ξ) * b)
    (hξ : 1 ≤ ‖1 - ξ‖)
    (hbM : M ≤ ‖b‖)
    (hu : ‖u - u'‖ ≤ e) (hv : ‖v - v'‖ ≤ e) :
    M - 2 * e ≤ ‖u' - v'‖ := by
  have h₁ : M ≤ ‖u - v‖ := by
    rw [hb, norm_mul]
    calc
      M ≤ ‖b‖ := hbM
      _ = 1 * ‖b‖ := by ring
      _ ≤ ‖1 - ξ‖ * ‖b‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have h₂ : u - v = (u - u') + (u' - v') + (v' - v) := by ring
  have h₃ : ‖u - v‖ ≤ ‖u - u'‖ + ‖u' - v'‖ + ‖v' - v‖ := by
    rw [h₂]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_sub_rev v' v] at h₃
  linarith

/-- Positive real part of the reciprocal kernel denominator. -/
theorem reciprocal_re_positive (z : ℂ) (h : 0 < z.re) :
    0 < (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (by
    intro hz
    simp [hz] at h))

/-- A positive-weight discrepancy transfers both lower bounds to occurrence counts. -/
theorem two_sided_occurrences (P N p n H D L : ℝ)
    (hH : 0 < H) (hD : 0 < D)
    (ht : L ≤ P + N) (hpnet : P - N ≤ L/2) (hnnet : N - P ≤ L/2)
    (hp : P ≤ D/H*p) (hn : N ≤ D/H*n) :
    (L/4/D)*H ≤ p ∧ (L/4/D)*H ≤ n := by
  have ht' := two_sided_mass P N L ht hpnet hnnet
  constructor
  · have h := frame_mass H D (L/4) 1 p hH hD (by simpa using ht'.1.trans hp)
    simpa using h
  · have h := frame_mass H D (L/4) 1 n hH hD (by simpa using ht'.2.trans hn)
    simpa using h

/-- The exact pole-free strip-to-prime normalization: sqrt(p) cosh(log(p)/2). -/
theorem prime_weight (r p : ℝ) (hr : 0 < r) (hp : r*r=p) :
    1 / (r * ((r + 1/r)/2)) = 2 / (p+1) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have heq : r * ((r + 1/r)/2) = (p+1)/2 := by
    rw [← hp]
    field_simp
  rw [heq]
  have h : p + 1 ≠ 0 := by rw [←hp]; positivity
  field_simp

/-- Arbitrarily large prime signal can dominate either sign of a finite conductor term. -/
theorem two_phase_signal (C P e M : ℝ) (h : |C| + M + e ≤ P)
    (he : 0 ≤ e) : C - P + e ≤ -M ∧ M ≤ C + P - e := by
  have h₁ : C ≤ |C| := le_abs_self C
  have h₂ : -C ≤ |C| := neg_le_abs C
  constructor <;> linarith

#print axioms prime_weight
#print axioms two_phase_signal
#print axioms reciprocal_re_positive
#print axioms two_sided_occurrences
#print axioms paired_coefficient
#print axioms one_row_outside
#print axioms weighted_mass_bound
#print axioms frame_mass
#print axioms half_distance_unique
#print axioms two_sided_mass
#print axioms paired_frame

end Nightfall.V21
```


## Moments.lean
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


## SpectralBridge.lean
```lean
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Frame

open Set Finset
open scoped BigOperators
namespace Nightfall.V21.Native

/-- Closed spectral observation window, with both coordinates of every zero. -/
def region (U H : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-U| ≤ H}

/-- The observation is genuinely finite: compactness, not a postulated finite table. -/
theorem region_subset_ball (U H : ℝ) :
    region U H ⊆ Metric.closedBall 0 (1+|U|+|H|) := by
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-U| ≤ H at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hi : |z.im| ≤ |z.im-U| + |U| := by
    calc
      |z.im| = |(z.im-U)+U| := by rw [sub_add_cancel]
      _ ≤ |z.im-U| + |U| := abs_add_le _ _
  have hh : H ≤ |H| := le_abs_self _
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz.1] at hn
  linarith [hz.2.1, hz.2.2]

theorem finite_window_support (f : ℂ → ℂ) (hf : MeromorphicOn f Set.univ)
    (U H : ℝ) :
    (MeromorphicOn.divisor f (region U H)).support.Finite := by
  have hh : MeromorphicOn f (Metric.closedBall 0 (1+|U|+|H|)) :=
    fun z _ => hf z (Set.mem_univ z)
  exact hh.divisor_support_finite_of_subset
    (isCompact_closedBall 0 (1+|U|+|H|)) (region_subset_ball U H)

noncomputable def window {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicOn (f i) Set.univ) (U H : ℝ) : Finset ℂ := by
  classical
  exact Finset.univ.biUnion fun i => (finite_window_support (f i) (hf i) U H).toFinset

theorem mem_window_iff {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicOn (f i) Set.univ) (U H : ℝ) (z : ℂ) :
    z ∈ window f hf U H ↔ ∃ i, MeromorphicOn.divisor (f i) (region U H) z ≠ 0 := by
  classical
  simp [window, Function.mem_support]

theorem window_in_region {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicOn (f i) Set.univ) (U H : ℝ) {z : ℂ}
    (hz : z ∈ window f hf U H) : z ∈ region U H := by
  obtain ⟨i, hi⟩ := (mem_window_iff f hf U H z).mp hz
  exact (MeromorphicOn.divisor (f i) (region U H)).supportWithinDomain hi

noncomputable def realDivisorCombination {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (a : ι → ℝ) (U H : ℝ) (z : ℂ) : ℝ :=
  ∑ i, a i * (MeromorphicOn.divisor (f i) (region U H) z : ℝ)

noncomputable def complexDivisorCombination {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (a : ι → ℂ) (U H : ℝ) (z : ℂ) : ℂ :=
  ∑ i, a i * (MeromorphicOn.divisor (f i) (region U H) z : ℂ)

noncomputable def positiveMass (s : Finset ℂ) (m : ℂ → ℝ) : ℝ :=
  ∑ z ∈ s, max (m z) 0

noncomputable def negativeMass (s : Finset ℂ) (m : ℂ → ℝ) : ℝ :=
  ∑ z ∈ s, max (-m z) 0

theorem positiveMass_nonneg (s : Finset ℂ) (m : ℂ → ℝ) :
    0 ≤ positiveMass s m := by
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem negativeMass_nonneg (s : Finset ℂ) (m : ℂ → ℝ) :
    0 ≤ negativeMass s m := by
  exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem mass_identity (s : Finset ℂ) (m : ℂ → ℝ) :
    positiveMass s m + negativeMass s m = ∑ z ∈ s, |m z| := by
  unfold positiveMass negativeMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rcases le_total 0 (m z) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

/-- A positive bounded test constrains signed mass on a finite zero window.
    The two tests may have completely different phases. -/
theorem probe_le_positiveMass (s : Finset ℂ) (m w : ℂ → ℝ) (D : ℝ)
    (hw : ∀ z ∈ s, 0 ≤ w z ∧ w z ≤ D) :
    (∑ z ∈ s, m z * w z) ≤ D * positiveMass s m := by
  unfold positiveMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  calc
    m z * w z ≤ max (m z) 0 * w z :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hw z hz).1
    _ = w z * max (m z) 0 := mul_comm _ _
    _ ≤ D * max (m z) 0 := mul_le_mul_of_nonneg_right (hw z hz).2 (le_max_right _ _)

theorem probe_ge_negativeMass (s : Finset ℂ) (m w : ℂ → ℝ) (D : ℝ)
    (hw : ∀ z ∈ s, 0 ≤ w z ∧ w z ≤ D) :
    -(D * negativeMass s m) ≤ ∑ z ∈ s, m z * w z := by
  have h := probe_le_positiveMass s (fun z => -m z) w D hw
  change (∑ z ∈ s, -m z * w z) ≤ D * negativeMass s m at h
  simp only [neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- Exact signed-occurrence conclusion from the two explicit-formula phase estimates.
    The input C is the conductor term and S is the independently computed prime signal.
    E accounts for the explicit formula and the omitted spectral tail. -/
theorem two_phase_window (s : Finset ℂ) (m wp wn : ℂ → ℝ)
    (H D C S E M : ℝ) (hH : 0 < H) (hD : 0 < D)
    (hwp : ∀ z ∈ s, 0 ≤ wp z ∧ wp z ≤ D/H)
    (hwn : ∀ z ∈ s, 0 ≤ wn z ∧ wn z ≤ D/H)
    (hp : |(∑ z ∈ s, m z * wp z) - (C+S)| ≤ E)
    (hn : |(∑ z ∈ s, m z * wn z) - (C-S)| ≤ E)
    (hS : |C|+M+E ≤ S) :
    (M/D)*H ≤ positiveMass s m ∧ (M/D)*H ≤ negativeMass s m := by
  have hp' := probe_le_positiveMass s m wp (D/H) hwp
  have hn' := probe_ge_negativeMass s m wn (D/H) hwn
  have hC₁ := le_abs_self C
  have hC₂ := neg_le_abs C
  have hp'' := neg_le_of_abs_le hp
  have hn'' := le_of_abs_le hn
  constructor
  · have h : M*1 ≤ D/H * positiveMass s m := by linarith
    simpa using frame_mass H D M 1 _ hH hD h
  · have h : M*1 ≤ D/H * negativeMass s m := by linarith
    simpa using frame_mass H D M 1 _ hH hD h

/-- Actual complex meromorphic-divisor endpoint of v21 §10, with the
    analytic explicit-formula phase estimates stated explicitly.
    This does not assert the estimates for automorphic L-functions. -/
theorem meromorphic_asymmetric_window {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℝ) (U H D C S E M : ℝ) (hH : 0 < H) (hD : 0 < D)
    (wp wn : ℂ → ℝ)
    (hwp : ∀ z ∈ region U H, 0 ≤ wp z ∧ wp z ≤ D/H)
    (hwn : ∀ z ∈ region U H, 0 ≤ wn z ∧ wn z ≤ D/H)
    (hp : |(∑ z ∈ window f hf U H,
       realDivisorCombination f a U H z * wp z) - (C+S)| ≤ E)
    (hn : |(∑ z ∈ window f hf U H,
       realDivisorCombination f a U H z * wn z) - (C-S)| ≤ E)
    (hS : |C|+M+E ≤ S) :
    (M/D)*H ≤ positiveMass (window f hf U H) (realDivisorCombination f a U H) ∧
    (M/D)*H ≤ negativeMass (window f hf U H) (realDivisorCombination f a U H) := by
  apply two_phase_window _ _ wp wn H D C S E M hH hD
  · intro z hz
    exact hwp z (window_in_region f hf U H hz)
  · intro z hz
    exact hwn z (window_in_region f hf U H hz)
  · exact hp
  · exact hn
  · exact hS

/-- The actual reciprocal-cosine test is positive off the critical line. -/
theorem reciprocal_cos_positive (w : ℂ) (hw : |w.re| ≤ 1) :
    0 < ((Complex.cos (w/2))⁻¹).re := by
  apply reciprocal_re_positive
  rw [Complex.cos_eq]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
  have hc : 0 < Real.cos (w/2).re := by
    apply Real.cos_pos_of_mem_Ioo
    have h := abs_le.mp hw
    have he : (w/2).re = w.re/2 := by
      simpa using Complex.div_ofReal_re w (2:ℝ)
    rw [he]
    constructor <;> linarith [Real.two_le_pi]
  exact mul_pos hc (Real.cosh_pos _)

/-- The divisor used on the compact region agrees with the unrestricted
    meromorphic order on every observed point. -/
theorem local_eq_global (f : ℂ → ℂ) (hf : MeromorphicOn f Set.univ)
    (U H : ℝ) {z : ℂ} (hz : z ∈ region U H) :
    MeromorphicOn.divisor f (region U H) z =
      MeromorphicOn.divisor f Set.univ z := by
  rw [MeromorphicOn.divisor_apply (fun z _ => hf z (Set.mem_univ z)) hz,
    MeromorphicOn.divisor_apply hf (Set.mem_univ z)]

/-- Exact finite-window truncation from an absolutely convergent global
    explicit formula (the infinite series is a real signed divisor sum). -/
theorem truncate_formula (s : Finset ℂ) (g : ℂ → ℝ) (C e t : ℝ)
    (hs : Summable g) (hglobal : |(∑' z, g z)-C| ≤ e)
    (htail : |∑' z : {z // z ∉ s}, g z| ≤ t) :
    |(∑ z ∈ s, g z)-C| ≤ e+t := by
  classical
  have hsplit := hs.sum_add_tsum_subtype_compl s
  have heq : (∑ z ∈ s, g z)-C =
      ((∑' z, g z)-C) - (∑' z : {z // z ∉ s}, g z) := by
    have hh := hsplit
    change (∑ z ∈ s, g z) + (∑' z : {z // z ∉ s}, g z) = (∑' z, g z) at hh
    linarith
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hglobal htail)

/-- A finite window of actual meromorphic divisors, not a toy table. -/
noncomputable def globalCombination {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (a : ι → ℝ) (z : ℂ) : ℝ :=
  ∑ i, a i * (MeromorphicOn.divisor (f i) Set.univ z : ℝ)

theorem globalCombination_eq_on_window {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℝ) (U H : ℝ) {z : ℂ} (hz : z ∈ window f hf U H) :
    globalCombination f a z = realDivisorCombination f a U H z := by
  unfold globalCombination realDivisorCombination
  apply Finset.sum_congr rfl
  intro i hi
  rw [local_eq_global (f i) (hf i) U H (window_in_region f hf U H hz)]

/-- The native endpoint takes separate *global* formula and tail error estimates.
    Neither the finite-window sign inequality nor the occurrence count is assumed. -/
theorem asymmetric_from_global {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℝ) (U H D C S e t M : ℝ) (hH : 0 < H) (hD : 0 < D)
    (wp wn : ℂ → ℝ)
    (hwp : ∀ z ∈ region U H, 0 ≤ wp z ∧ wp z ≤ D/H)
    (hwn : ∀ z ∈ region U H, 0 ≤ wn z ∧ wn z ≤ D/H)
    (hsp : Summable (fun z => globalCombination f a z * wp z))
    (hsn : Summable (fun z => globalCombination f a z * wn z))
    (hp : |(∑' z, globalCombination f a z * wp z) - (C+S)| ≤ e)
    (hn : |(∑' z, globalCombination f a z * wn z) - (C-S)| ≤ e)
    (htp : |∑' z : {z // z ∉ window f hf U H}, globalCombination f a z * wp z| ≤ t)
    (htn : |∑' z : {z // z ∉ window f hf U H}, globalCombination f a z * wn z| ≤ t)
    (hS : |C|+M+(e+t) ≤ S) :
    (M/D)*H ≤ positiveMass (window f hf U H) (realDivisorCombination f a U H) ∧
    (M/D)*H ≤ negativeMass (window f hf U H) (realDivisorCombination f a U H) := by
  have hpeq : (∑ z ∈ window f hf U H, globalCombination f a z * wp z) =
      (∑ z ∈ window f hf U H, realDivisorCombination f a U H z * wp z) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [globalCombination_eq_on_window f hf a U H hz]
  have hneq : (∑ z ∈ window f hf U H, globalCombination f a z * wn z) =
      (∑ z ∈ window f hf U H, realDivisorCombination f a U H z * wn z) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [globalCombination_eq_on_window f hf a U H hz]
  have hpp := truncate_formula (window f hf U H) (fun z => globalCombination f a z * wp z)
    (C+S) e t hsp hp htp
  have hnn := truncate_formula (window f hf U H) (fun z => globalCombination f a z * wn z)
    (C-S) e t hsn hn htn
  rw [hpeq] at hpp
  rw [hneq] at hnn
  exact meromorphic_asymmetric_window f hf a U H D C S (e+t) M hH hD wp wn hwp hwn hpp hnn hS

#print axioms truncate_formula
#print axioms asymmetric_from_global

#print axioms finite_window_support
#print axioms mem_window_iff
#print axioms window_in_region
#print axioms mass_identity
#print axioms two_phase_window
#print axioms meromorphic_asymmetric_window
#print axioms reciprocal_cos_positive
end Nightfall.V21.Native
```


## AnalyticKernel.lean
```lean
import SpectralBridge
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set Filter Finset MeasureTheory
open scoped Topology BigOperators
namespace Nightfall.V21.Native

theorem cos_re_exact (w : ℂ) :
    (Complex.cos (w/2)).re = Real.cos (w/2).re * Real.cosh (w/2).im := by
  rw [Complex.cos_eq, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]

theorem cos_half_positive : 0 < Real.cos (1/2) := by
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩

theorem cosh_exp_lower (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  have he : Real.cosh |y| = Real.cosh y := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [← he, Real.cosh_eq]
  linarith [Real.exp_pos (-|y|)]

theorem cos_half_bound (w : ℂ) (hw : |w.re| ≤ 1) :
    Real.cos (1/2) ≤ Real.cos (w/2).re := by
  rw [← Real.cos_abs (x := (w/2).re)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · linarith [Real.two_le_pi]
  · have hre : (w/2).re = w.re/2 := by simp
    rw [hre, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith

/-- The actual reciprocal cosine kernel obeys the exponential strip bound. -/
theorem reciprocal_cos_exp_bound (w : ℂ) (hw : |w.re| ≤ 1) :
    ‖(Complex.cos (w/2))⁻¹‖ ≤
       (2/Real.cos (1/2)) * Real.exp (-|w.im|/2) := by
  have hc := cos_half_positive
  have hy : (w/2).im = w.im/2 := by simp
  have hl : Real.cos (1/2) * (Real.exp (|w.im|/2)/2) ≤
      (Complex.cos (w/2)).re := by
    rw [cos_re_exact, hy]
    have hh := cosh_exp_lower (w.im/2)
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    exact mul_le_mul (cos_half_bound w hw) hh
      (div_nonneg (Real.exp_pos _).le (by norm_num))
      (hc.le.trans (cos_half_bound w hw))
  have hnorm := Complex.re_le_norm (Complex.cos (w/2))
  have hpos : 0 < Real.cos (1/2) * (Real.exp (|w.im|/2)/2) := by positivity
  have hinv := one_div_le_one_div_of_le hpos (hl.trans hnorm)
  rw [norm_inv, ← one_div]
  calc
    1/‖Complex.cos (w/2)‖ ≤ 1/(Real.cos (1/2) * (Real.exp (|w.im|/2)/2)) := hinv
    _ = (2/Real.cos (1/2)) * Real.exp (-|w.im|/2) := by
      rw [show -|w.im|/2 = -(|w.im|/2) by ring, Real.exp_neg]
      field_simp

/-- Re of the actual box-averaged reciprocal cosine is nonnegative in the strip. -/
noncomputable def averagedCos (V : ℝ) (w : ℂ) : ℂ :=
  (↑(1/(2*V):ℝ):ℂ) * ∫ u in Icc (-V) V, (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹

theorem averagedCos_re_nonneg (V : ℝ) (w : ℂ) (hV : 0 < V)
    (hw : |w.re| ≤ 1)
    (hi : IntegrableOn (fun u : ℝ => (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹)
      (Icc (-V) V)) :
    0 ≤ (averagedCos V w).re := by
  unfold averagedCos
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_nonneg (by positivity)
  change 0 ≤ RCLike.re (∫ u in Icc (-V) V, (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹)
  rw [← integral_re hi]
  apply integral_nonneg
  intro u
  apply (reciprocal_cos_positive _ _).le
  simpa [Complex.add_re, Complex.mul_re] using hw

open Complex.HadamardThreeLines

/-- Kernel-certified harmonic positivity on a closed strip, by applying the
    Mathlib Hadamard three-lines theorem to exp(-Phi). This discharges the
    complex analytic maximum principle in v21 §10.2, including off-line zeros. -/
theorem strip_re_nonneg (Φ : ℂ → ℂ) (l r B : ℝ) (hlr : l < r)
    (hd : DiffContOnCl ℂ Φ (verticalStrip l r))
    (hB : ∀ z ∈ verticalClosedStrip l r, ‖Φ z‖ ≤ B)
    (hleft : ∀ z : ℂ, z.re = l → 0 ≤ (Φ z).re)
    (hright : ∀ z : ℂ, z.re = r → 0 ≤ (Φ z).re)
    {w : ℂ} (hw : w ∈ verticalClosedStrip l r) :
    0 ≤ (Φ w).re := by
  let F : ℂ → ℂ := fun z => Complex.exp (-Φ z)
  have hF : DiffContOnCl ℂ F (verticalStrip l r) := by
    constructor
    · exact hd.differentiableOn.neg.cexp
    · exact hd.continuousOn.neg.cexp
  have hFB : BddAbove ((norm ∘ F) '' verticalClosedStrip l r) := by
    refine ⟨Real.exp B, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    change ‖Complex.exp (-Φ z)‖ ≤ Real.exp B
    rw [Complex.norm_exp, Complex.neg_re]
    have hnr : -(Φ z).re ≤ ‖Φ z‖ := by simpa using Complex.re_le_norm (-Φ z)
    exact Real.exp_le_exp.mpr (hnr.trans (hB z hz))
  have hFl : ∀ z ∈ Complex.re ⁻¹' {l}, ‖F z‖ ≤ (1:ℝ) := by
    intro z hz
    change z.re = l at hz
    show ‖Complex.exp (-Φ z)‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hleft z hz))
  have hFr : ∀ z ∈ Complex.re ⁻¹' {r}, ‖F z‖ ≤ (1:ℝ) := by
    intro z hz
    change z.re = r at hz
    show ‖Complex.exp (-Φ z)‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hright z hz))
  have hb := norm_le_interp_of_mem_verticalClosedStrip' hlr hw hF hFB hFl hFr
  simp only [Real.one_rpow, mul_one] at hb
  change ‖Complex.exp (-Φ w)‖ ≤ 1 at hb
  rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero] at hb
  exact neg_nonpos.mp (Real.exp_le_exp.mp hb)

#print axioms reciprocal_cos_exp_bound
#print axioms averagedCos_re_nonneg
#print axioms strip_re_nonneg
end Nightfall.V21.Native
```


## InfiniteMoments.lean
```lean
import Moments
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

open Finset Filter
open scoped Topology BigOperators
namespace Nightfall.V21.Moments

/-- The interpolation now applies to actual summable prime-power series,
    not only finite enumerations: the finite sums converge along the
    directed filter of all finite subsets. -/
theorem infinite_weighted_moment_cs {ι : Type*} (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (j k m : ℕ) (h : m+m=j+k)
    (hj : Summable (fun i => w i*x i^j))
    (hk : Summable (fun i => w i*x i^k))
    (hm : Summable (fun i => w i*x i^m)) :
    (∑' i, w i*x i^m)^2 ≤ (∑' i, w i*x i^j)*(∑' i, w i*x i^k) := by
  exact le_of_tendsto_of_tendsto' (hm.hasSum.pow 2)
    (Filter.Tendsto.mul hj.hasSum hk.hasSum)
    (fun s => weighted_moment_cs s w x (fun i _ => hw i) (fun i _ => hx i) j k m h)

/-- The infinite moment interpolation S₂³ ≤ S₁² S₄. -/
theorem infinite_moment_interpolation {ι : Type*} (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (h1 : Summable (fun i => w i*x i^1))
    (h2 : Summable (fun i => w i*x i^2))
    (h3 : Summable (fun i => w i*x i^3))
    (h4 : Summable (fun i => w i*x i^4)) :
    (∑' i, w i*x i^2)^3 ≤ (∑' i, w i*x i^1)^2 * (∑' i, w i*x i^4) := by
  have h12 := infinite_weighted_moment_cs w x hw hx 1 3 2 (by decide) h1 h3 h2
  have h23 := infinite_weighted_moment_cs w x hw hx 2 4 3 (by decide) h2 h4 h3
  apply moment_interpolation _ _ _ _ _ _ _ _ h12 h23
  all_goals exact tsum_nonneg (fun i => mul_nonneg (hw i) (pow_nonneg (hx i) _))

/-- First absolute moment threshold on the full series, including every power.
    B and D are scaled moment bounds, L the resulting lower threshold. -/
theorem infinite_first_mass_lower {ι : Type*} (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (h1 : Summable (fun i => w i*x i^1))
    (h2 : Summable (fun i => w i*x i^2))
    (h3 : Summable (fun i => w i*x i^3))
    (h4 : Summable (fun i => w i*x i^4))
    (t B D L : ℝ) (ht : 0 < t) (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L)
    (hB' : B ≤ t*(∑' i, w i*x i^2))
    (hD' : t*(∑' i, w i*x i^4) ≤ D)
    (hL' : L^2*D < B^3) :
    L < t*(∑' i, w i*x i^1) := by
  have h12 := infinite_weighted_moment_cs w x hw hx 1 3 2 (by decide) h1 h3 h2
  have h23 := infinite_weighted_moment_cs w x hw hx 2 4 3 (by decide) h2 h4 h3
  apply first_mass_lower t _ _ _ _ B D L ht _ _ _ _ h12 h23 hB hD hL hB' hD' hL'
  all_goals exact tsum_nonneg (fun i => mul_nonneg (hw i) (pow_nonneg (hx i) _))

/-- Removing all proper prime powers and higher residue degrees uses a fourth
    moment, not a pointwise Satake exponent. The inequality holds for any
    omitted set (encoded by an arbitrary subtype), no finiteness assumption. -/
theorem infinite_omitted_second {ι : Type*} (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (h0 : Summable (fun i => w i*x i^0))
    (h2 : Summable (fun i => w i*x i^2))
    (h4 : Summable (fun i => w i*x i^4)) (t W D : ℝ)
    (ht : 0 < t) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hw' : (∑' i, w i) ≤ W)
    (hd' : t*(∑' i, w i*x i^4) ≤ D) :
    t*(∑' i, w i*x i^2)^2 ≤ W*D := by
  have hc := infinite_weighted_moment_cs w x hw hx 0 4 2 (by decide) h0 h4 h2
  simp only [pow_zero, mul_one] at hc
  calc
    t*(∑' i, w i*x i^2)^2 ≤ t*((∑' i, w i)*(∑' i, w i*x i^4)) :=
      mul_le_mul_of_nonneg_left hc ht.le
    _ = (∑' i, w i)*(t*(∑' i, w i*x i^4)) := by ring
    _ ≤ W*D := mul_le_mul hw' hd'
      (mul_nonneg ht.le (tsum_nonneg (fun i => mul_nonneg (hw i) (pow_nonneg (hx i) _)))) hW

#print axioms infinite_weighted_moment_cs
#print axioms infinite_moment_interpolation
#print axioms infinite_first_mass_lower
#print axioms infinite_omitted_second
end Nightfall.V21.Moments
```


## Recovery.lean
```lean
import SpectralBridge
import InfiniteMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Finset
open scoped BigOperators
namespace Nightfall.V21.Native

/-- Exact product law for the actual meromorphic functions in the isobaric sum. -/
theorem product_window_divisor {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (hnz : ∀ i z, meromorphicOrderAt (f i) z ≠ ⊤) (n : ι → ℕ)
    (U H : ℝ) :
    MeromorphicOn.divisor (∏ i, f i ^ n i) (region U H) =
      ∑ i, n i • MeromorphicOn.divisor (f i) (region U H) := by
  classical
  have hh (i : ι) : MeromorphicOn (f i) (region U H) :=
    fun z _ => hf i z (mem_univ z)
  rw [MeromorphicOn.divisor_prod (s := Finset.univ) (f := fun i => f i ^ n i)
    (fun i _ => (hh i).pow _) (fun i _ z hz => ?_)]
  · apply Finset.sum_congr rfl
    intro i hi
    exact MeromorphicOn.divisor_pow (hh i) (n i)
  · rw [meromorphicOrderAt_pow (hh i z hz)]
    cases h : meromorphicOrderAt (f i) z with
    | top => exact False.elim (hnz i z h)
    | coe m =>
      rw [← WithTop.coe_natCast, ← WithTop.coe_mul]
      exact WithTop.coe_ne_top

/-- If measured data are closer than half the spectral L1 separation, the
    integral isobaric multiplicity vector is unique, with no upper bound on it. -/
theorem window_decoder_unique {ι : Type*} [Fintype ι]
    (s : Finset ℂ) (obs : (ι → ℤ) → ℂ → ℝ) (x y : ι → ℤ)
    (readout : ℂ → ℝ) (d : ℝ)
    (hsep : x ≠ y → d ≤ ∑ z ∈ s, |obs x z-obs y z|)
    (hx : (∑ z ∈ s, |obs x z-readout z|) < d/2)
    (hy : (∑ z ∈ s, |obs y z-readout z|) < d/2) :
    x=y := by
  by_contra hne
  have h := hsep hne
  have hupper : (∑ z ∈ s, |obs x z-obs y z|) ≤
      (∑ z ∈ s, |obs x z-readout z|) + (∑ z ∈ s, |obs y z-readout z|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z hz
    have he : obs x z-obs y z = (obs x z-readout z)-(obs y z-readout z) := by ring
    rw [he]
    exact abs_sub _ _
  linarith

/-- Exact weight comparison from v21 addendum. -/
theorem prime_weight_comparison (p s : ℝ) (hp : 2 ≤ p) (hs : 1 ≤ s) :
    Real.log p/(2*p^s) ≤ Real.log p/(p+1) := by
  have hp' : 0 < p := by linarith
  have hh : p ≤ p^s := by
    calc
      p = p ^ (1:ℝ) := (Real.rpow_one p).symm
      _ ≤ p^s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
  have hden : p+1 ≤ 2*p^s := by linarith
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hden

/-- Derive the finite prime menu conductor-overwhelming threshold directly
    from scaled second and fourth moments. All weights are the exact
    expressions appearing in the analytic explicit formula. -/
theorem prime_menu_from_moments {ι : Type*}
    (P : Finset ι) (p x : ι → ℝ) (s t B D L : ℝ)
    (hp : ∀ i ∈ P, 2 ≤ p i) (hx : ∀ i ∈ P, 0 ≤ x i)
    (hs : 1 ≤ s) (ht : 0 < t) (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L)
    (h2 : B ≤ t*(∑ i ∈ P, (Real.log (p i)/(p i)^s)*x i^2))
    (h4 : t*(∑ i ∈ P, (Real.log (p i)/(p i)^s)*x i^4) ≤ D)
    (hgap : L^2*D < B^3) :
    L < t*(2*∑ i ∈ P, (Real.log (p i)/(p i+1))*x i) := by
  let w : ι → ℝ := fun i => Real.log (p i)/(p i)^s
  have hw : ∀ i ∈ P, 0 ≤ w i := by
    intro i hi
    have hh := hp i hi
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hc12 := Moments.weighted_moment_cs P w x hw hx 1 3 2 (by decide)
  have hc23 := Moments.weighted_moment_cs P w x hw hx 2 4 3 (by decide)
  simp only [pow_one] at hc12
  have hmass := Moments.first_mass_lower t
      (∑ i ∈ P,w i*x i) (∑ i ∈ P,w i*x i^2)
      (∑ i ∈ P,w i*x i^3) (∑ i ∈ P,w i*x i^4) B D L ht
      (sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi))
      (sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _))
      (sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _))
      (sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hx i hi) _))
      hc12 hc23 hB hD hL h2 h4 hgap
  apply hmass.trans_le
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh := prime_weight_comparison (p i) s (hp i hi) hs
  have h' : w i ≤ 2*(Real.log (p i)/(p i+1)) := by
    dsimp [w]
    have he : Real.log (p i)/(2*(p i)^s) = (Real.log (p i)/(p i)^s)/2 := by ring
    rw [he] at hh
    linarith
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right h' (hx i hi)

#print axioms product_window_divisor
#print axioms window_decoder_unique
#print axioms prime_weight_comparison
#print axioms prime_menu_from_moments
end Nightfall.V21.Native
```


## Endpoints.lean
```lean
import Recovery
import AnalyticKernel

open Set Finset
open scoped BigOperators
namespace Nightfall.V21.Native

noncomputable def globalComplexCombination {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, a i * (MeromorphicOn.divisor (f i) Set.univ z : ℂ)

theorem globalComplexCombination_eq_on_window {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℂ) (U H : ℝ) {z : ℂ} (hz : z ∈ window f hf U H) :
    globalComplexCombination f a z = complexDivisorCombination f a U H z := by
  unfold globalComplexCombination complexDivisorCombination
  apply Finset.sum_congr rfl
  intro i hi
  rw [local_eq_global (f i) (hf i) U H (window_in_region f hf U H hz)]

/-- Transfer a complete, convergent complex explicit formula to a finite window. -/
theorem truncate_complex_formula (s : Finset ℂ) (g : ℂ → ℂ) (b : ℂ) (e t : ℝ)
    (hs : Summable g) (hglobal : ‖(∑' z, g z)-b‖ ≤ e)
    (htail : ‖∑' z : {z // z ∉ s}, g z‖ ≤ t) :
    ‖(∑ z ∈ s, g z)-b‖ ≤ e+t := by
  classical
  have hsplit := hs.sum_add_tsum_subtype_compl s
  have heq : (∑ z ∈ s, g z)-b =
      ((∑' z, g z)-b) - (∑' z : {z // z ∉ s}, g z) := by
    have hh := hsplit
    change (∑ z ∈ s, g z) + (∑' z : {z // z ∉ s}, g z) = (∑' z, g z) at hh
    rw [← hh]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add hglobal htail)

/-- The actual complex spectral frame inequality in v21, derived from one
    separating calibrated prime observation, inverse-width kernel leverage,
    the global explicit formula and its off-window tail. -/
theorem frame_from_global {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℂ) (U H D B e t M : ℝ) (hH : 0 < H) (hD : 0 < D)
    (W : ℂ → ℂ) (b : ℂ)
    (hw : ∀ z ∈ region U H, ‖W z‖ ≤ D/H)
    (hsep : B ≤ ‖b‖)
    (hs : Summable (fun z => globalComplexCombination f a z * W z))
    (hglobal : ‖(∑' z, globalComplexCombination f a z * W z) - b‖ ≤ e)
    (htail : ‖∑' z : {z // z ∉ window f hf U H},
      globalComplexCombination f a z * W z‖ ≤ t)
    (hmargin : M+e+t ≤ B) :
    (M/D)*H ≤ ∑ z ∈ window f hf U H, ‖complexDivisorCombination f a U H z‖ := by
  let s := window f hf U H
  let g := fun z => globalComplexCombination f a z * W z
  let m := complexDivisorCombination f a U H
  have htr := truncate_complex_formula s g b e t hs hglobal htail
  have hsum : (∑ z ∈ s, g z) = ∑ z ∈ s, m z * W z := by
    apply Finset.sum_congr rfl
    intro z hz
    change globalComplexCombination f a z * W z =
      complexDivisorCombination f a U H z * W z
    rw [globalComplexCombination_eq_on_window f hf a U H hz]
  rw [hsum] at htr
  have hupper := weighted_mass_bound s m W D H hH
    (fun z hz => hw z (window_in_region f hf U H hz))
  have htriangle : ‖b‖ ≤ ‖∑ z ∈ s, m z * W z‖ +
      ‖(∑ z ∈ s, m z * W z)-b‖ := by
    have h := norm_sub_le (∑ z ∈ s, m z * W z) ((∑ z ∈ s, m z * W z)-b)
    rwa [sub_sub_cancel] at h
  have hM : M*1 ≤ D/H*(∑ z ∈ s, ‖m z‖) := by linarith
  simpa [s,m] using frame_mass H D M 1 _ hH hD hM

/-- Actual meromorphic divisor difference is the divisor combination of the
    difference of the integer multiplicity vectors. -/
theorem integer_combination_sub {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (x y : ι → ℤ) (U H : ℝ) (z : ℂ) :
    realDivisorCombination f (fun i => (x i:ℝ)) U H z -
      realDivisorCombination f (fun i => (y i:ℝ)) U H z =
    realDivisorCombination f (fun i => ((x-y) i:ℝ)) U H z := by
  unfold realDivisorCombination
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  simp [sub_mul]

/-- End-to-end recovery in a real signed zero window from the frame separation,
    for unbounded integral constituent multiplicities. -/
theorem actual_window_decoder_unique {ι : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (U H d : ℝ) (x y : ι → ℤ) (readout : ℂ → ℝ)
    (hframe : ∀ v : ι → ℤ, v ≠ 0 →
      d ≤ ∑ z ∈ window f hf U H, |realDivisorCombination f (fun i => (v i:ℝ)) U H z|)
    (hx : (∑ z ∈ window f hf U H,
       |realDivisorCombination f (fun i => (x i:ℝ)) U H z - readout z|) < d/2)
    (hy : (∑ z ∈ window f hf U H,
       |realDivisorCombination f (fun i => (y i:ℝ)) U H z - readout z|) < d/2) :
    x=y := by
  apply window_decoder_unique (window f hf U H)
    (fun v => realDivisorCombination f (fun i => (v i:ℝ)) U H)
    x y readout d _ hx hy
  intro hne
  simp_rw [integer_combination_sub]
  exact hframe (x-y) (sub_ne_zero.mpr hne)

/-- Direct nonlinear moment-to-zero consequence. The finite prime menu is
    evaluated with the literal log(p)/(p+1) coefficient, not a free scalar.
    The remaining analytic hypotheses are the two explicit formulas and tails;
    the conductor dominance and the two asymmetric counts are both proved. -/
theorem asymmetric_from_moment_menu {ι κ : Type*} [Fintype ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) Set.univ)
    (a : ι → ℝ) (P : Finset κ) (p x : κ → ℝ)
    (U H D C e τ M s t B Q : ℝ)
    (hH : 0 < H) (hD : 0 < D)
    (hp : ∀ i ∈ P, 2 ≤ p i) (hx : ∀ i ∈ P, 0 ≤ x i)
    (hs : 1 ≤ s) (ht : 0 < t) (hB : 0 < B) (hQ : 0 < Q)
    (hL : 0 ≤ t*(|C|+M+(e+τ)))
    (h2 : B ≤ t*(∑ i ∈ P, (Real.log (p i)/(p i)^s)*x i^2))
    (h4 : t*(∑ i ∈ P, (Real.log (p i)/(p i)^s)*x i^4) ≤ Q)
    (hgap : (t*(|C|+M+(e+τ)))^2*Q < B^3)
    (wp wn : ℂ → ℝ)
    (hwp : ∀ z ∈ region U H, 0 ≤ wp z ∧ wp z ≤ D/H)
    (hwn : ∀ z ∈ region U H, 0 ≤ wn z ∧ wn z ≤ D/H)
    (hsp : Summable (fun z => globalCombination f a z * wp z))
    (hsn : Summable (fun z => globalCombination f a z * wn z))
    (hfp : |(∑' z, globalCombination f a z * wp z) -
       (C+2*(∑ i ∈ P, (Real.log (p i)/(p i+1))*x i))| ≤ e)
    (hfn : |(∑' z, globalCombination f a z * wn z) -
       (C-2*(∑ i ∈ P, (Real.log (p i)/(p i+1))*x i))| ≤ e)
    (htp : |∑' z : {z // z ∉ window f hf U H}, globalCombination f a z * wp z| ≤ τ)
    (htn : |∑' z : {z // z ∉ window f hf U H}, globalCombination f a z * wn z| ≤ τ) :
    (M/D)*H ≤ positiveMass (window f hf U H) (realDivisorCombination f a U H) ∧
    (M/D)*H ≤ negativeMass (window f hf U H) (realDivisorCombination f a U H) := by
  have hh := prime_menu_from_moments P p x s t B Q (t*(|C|+M+(e+τ)))
    hp hx hs ht hB hQ hL h2 h4 hgap
  have hmargin : |C|+M+(e+τ) < 2*(∑ i ∈ P, (Real.log (p i)/(p i+1))*x i) := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h ht.le)) hh
  exact asymmetric_from_global f hf a U H D C
    (2*(∑ i ∈ P, (Real.log (p i)/(p i+1))*x i)) e τ M hH hD
    wp wn hwp hwn hsp hsn hfp hfn htp htn hmargin.le

#print axioms truncate_complex_formula
#print axioms frame_from_global
#print axioms actual_window_decoder_unique
#print axioms asymmetric_from_moment_menu
end Nightfall.V21.Native
```


## TailLimits.lean
```lean
import AnalyticKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set MeasureTheory
open scoped Topology
namespace Nightfall.V21.Native

/-- Integrable Laplace density bounding the reciprocal cosine everywhere
    on the strip. The integral is exactly four. -/
theorem integrable_exp_abs_half : Integrable (fun x : ℝ => Real.exp (-|x|/2)) := by
  have hleft : IntegrableOn (fun x : ℝ => Real.exp (-|x|/2)) (Iic 0) := by
    apply (integrableOn_congr_fun (f := fun x : ℝ => Real.exp ((1/2)*x))
      (g := fun x : ℝ => Real.exp (-|x|/2)) ?_ measurableSet_Iic).1
    · exact integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/2) 0
    · intro x hx
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp hx)]
      congr 1
      ring
  have hright : IntegrableOn (fun x : ℝ => Real.exp (-|x|/2)) (Ioi 0) := by
    apply (integrableOn_congr_fun (f := fun x : ℝ => Real.exp ((-1/2)*x))
      (g := fun x : ℝ => Real.exp (-|x|/2)) ?_ measurableSet_Ioi).1
    · exact integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0
    · intro x hx
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hx)]
      congr 1
      ring
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

theorem integral_exp_abs_half :
    (∫ x : ℝ, Real.exp (-|x|/2)) = 4 := by
  have hleft : (∫ x : ℝ in Iic 0, Real.exp (-|x|/2)) = 2 := by
    rw [setIntegral_congr_fun measurableSet_Iic
       (g := fun x : ℝ => Real.exp ((1/2)*x))]
    · rw [integral_exp_mul_Iic (by norm_num : (0:ℝ)<1/2)]
      norm_num
    · intro x hx
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp hx)]
      congr 1
      ring
  have hright : (∫ x : ℝ in Ioi 0, Real.exp (-|x|/2)) = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ => Real.exp ((-1/2)*x))]
    · rw [integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0)]
      norm_num
    · intro x hx
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hx)]
      congr 1
      ring
  rw [← integral_add_compl measurableSet_Iic integrable_exp_abs_half, compl_Iic,
    hleft, hright]
  norm_num

/-- The real exponential majorant has uniformly bounded translated
    finite-window integrals. -/
theorem shifted_exp_abs_bound (y V : ℝ) :
    (∫ u in Icc (-V) V, Real.exp (-|y+u|/2)) ≤ 4 := by
  have hi : Integrable (fun u : ℝ => Real.exp (-|y+u|/2)) := by
    simpa [add_comm] using integrable_exp_abs_half.comp_add_right y
  have h := integral_mono_measure (Measure.restrict_le_self (s := Icc (-V) V)
    (μ := volume)) (Filter.Eventually.of_forall (fun u : ℝ => (Real.exp_pos (-|y+u|/2)).le)) hi
  have heq : (∫ u : ℝ, Real.exp (-|y+u|/2)) = 4 := by
    rw [integral_add_left_eq_self (fun u : ℝ => Real.exp (-|u|/2)) y, integral_exp_abs_half]
  exact h.trans_eq heq

/-- Inverse-width bound for the ACTUAL nonnegative averaged kernel.
    C=4/cos(1/2), independent of U,V and all zero locations. -/
theorem averagedCos_norm_bound (V : ℝ) (w : ℂ) (hV : 0 < V)
    (hw : |w.re| ≤ 1)
    (hi : IntegrableOn (fun u : ℝ => (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹)
      (Icc (-V) V)) :
    ‖averagedCos V w‖ ≤ (4/Real.cos (1/2))/V := by
  let g : ℝ → ℂ := fun u => (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹
  have hmajor : ∀ u : ℝ, ‖g u‖ ≤ (2/Real.cos (1/2))*Real.exp (-|w.im+u|/2) := by
    intro u
    have hwr : |(w+(u:ℂ)*Complex.I).re| ≤ 1 := by simpa [Complex.add_re, Complex.mul_re] using hw
    simpa [g, Complex.add_im, Complex.mul_im] using reciprocal_cos_exp_bound (w+(u:ℂ)*Complex.I) hwr
  have hnorm : (∫ u in Icc (-V) V, ‖g u‖) ≤
      ∫ u in Icc (-V) V, (2/Real.cos (1/2))*Real.exp (-|w.im+u|/2) := by
    apply integral_mono hi.norm
    · exact ((by simpa [add_comm] using integrable_exp_abs_half.comp_add_right w.im :
        Integrable (fun u : ℝ => Real.exp (-|w.im+u|/2))).const_mul _).integrableOn
    · exact hmajor
  rw [integral_const_mul] at hnorm
  have hcos := cos_half_positive
  have htotal : ‖∫ u in Icc (-V) V, g u‖ ≤ (2/Real.cos (1/2))*4 :=
    (norm_integral_le_integral_norm g).trans (hnorm.trans
      (mul_le_mul_of_nonneg_left (shifted_exp_abs_bound w.im V) (by positivity)))
  unfold averagedCos
  change ‖(↑(1/(2*V):ℝ):ℂ) * (∫ u in Icc (-V) V, g u)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    1/(2*V)*‖∫ u in Icc (-V) V, g u‖ ≤
        1/(2*V)*((2/Real.cos (1/2))*4) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (4/Real.cos (1/2))/V := by field_simp

/-- The log-log-scale exponential tail vanishes against the logarithmic
    growth in zero counts, without an RH hypothesis. -/
theorem loglog_tail_tendsto_zero (A k : ℝ) (h : 1 < k*A) :
    Tendsto (fun U : ℝ => Real.exp (-k*(A*Real.log (Real.log U))) * Real.log U)
      atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (y := k*A-1) (by linarith)).comp Real.tendsto_log_atTop
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with U hU
  have hlog : 0 < Real.log U := Real.log_pos hU
  change (Real.log U)^(-(k*A-1)) =
    Real.exp (-k*(A*Real.log (Real.log U)))*Real.log U
  rw [show -(k*A-1) = -k*A+1 by ring, Real.rpow_add hlog,
      Real.rpow_one, Real.rpow_def_of_pos hlog]
  congr 1
  ring_nf

#print axioms integrable_exp_abs_half
#print axioms integral_exp_abs_half
#print axioms shifted_exp_abs_bound
#print axioms averagedCos_norm_bound
#print axioms loglog_tail_tendsto_zero
end Nightfall.V21.Native
```


## RieszKernel.lean
```lean
import TailLimits
import Mathlib.Analysis.Complex.Hadamard
open Set Filter MeasureTheory Finset
open scoped Topology BigOperators
namespace Nightfall.V21.Native

theorem reciprocal_cos_continuous :
    ContinuousOn (fun w : ℂ => (Complex.cos (w/2))⁻¹) {w | |w.re| ≤ 1} := by
  apply ContinuousOn.inv₀ (by fun_prop)
  intro w hw hz
  have hh := reciprocal_cos_positive w hw
  simp [hz] at hh

theorem average_integrable (V : ℝ) (w : ℂ) (hw : |w.re| ≤ 1) :
    IntegrableOn (fun u : ℝ => (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹)
      (Icc (-V) V) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply reciprocal_cos_continuous.comp (by fun_prop)
  intro u hu
  change |(w+(u:ℂ)*Complex.I).re| ≤ 1
  simpa [Complex.add_re, Complex.mul_re] using hw

/-- A common strictly positive lower bound on the central rectangle. -/
theorem reciprocal_cos_uniform_positive :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, |w.re| ≤ 1 → |w.im| ≤ 1 →
      c ≤ ((Complex.cos (w/2))⁻¹).re := by
  let K : Set ℂ := {w | |w.re| ≤ 1 ∧ |w.im| ≤ 1}
  have hK : IsClosed K := by
    exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
      (isClosed_le (Complex.continuous_im.abs) continuous_const)
  have hb : K ⊆ Metric.closedBall 0 2 := by
    intro w hw
    change |w.re| ≤ 1 ∧ |w.im| ≤ 1 at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Complex.norm_le_abs_re_add_abs_im w, hw.1, hw.2]
  have hc := (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset hK hb
  have hne : K.Nonempty := ⟨0, by simp [K]⟩
  have hcont : ContinuousOn (fun w : ℂ => ((Complex.cos (w/2))⁻¹).re) K := by
    exact Complex.continuous_re.comp_continuousOn (reciprocal_cos_continuous.mono
      (fun w hw => hw.1))
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn hne hcont
  exact ⟨_, reciprocal_cos_positive w hw.1, fun z hzr hzi => hm ⟨hzr,hzi⟩⟩

/-- Native real-part and norm bounds without any integrability assumptions. -/
theorem averagedCos_bounds (V : ℝ) (w : ℂ) (hV : 0 < V) (hw : |w.re| ≤ 1) :
    0 ≤ (averagedCos V w).re ∧ ‖averagedCos V w‖ ≤ (4/Real.cos (1/2))/V :=
  ⟨averagedCos_re_nonneg V w hV hw (average_integrable V w hw),
    averagedCos_norm_bound V w hV hw (average_integrable V w hw)⟩

/-- The central inverse-linear lower bound used in v21 Section 9. -/
theorem averagedCos_central_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : ℝ) (w : ℂ), 1 ≤ V → |w.re| ≤ 1 →
      |w.im| ≤ V-1 → c/V ≤ (averagedCos V w).re := by
  obtain ⟨c, hc, h⟩ := reciprocal_cos_uniform_positive
  refine ⟨c,hc,?_⟩
  intro V w hV hw hy
  let J : ℝ → ℂ := fun u => (Complex.cos ((w+(u:ℂ)*Complex.I)/2))⁻¹
  let T := Icc (-V) V
  let S := Icc (-w.im-1) (-w.im+1)
  have hT : IntegrableOn J T := average_integrable V w hw
  have hsub : S ⊆ T := by
    intro u hu
    have ha := abs_le.mp hy
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hreal : IntegrableOn (fun u => (J u).re) T := hT.re
  have hnonneg (u : ℝ) : 0 ≤ (J u).re := by
    apply (reciprocal_cos_positive _ _).le
    simpa [Complex.add_re, Complex.mul_re] using hw
  have hsmall : (∫ u in S, c) ≤ ∫ u in S, (J u).re := by
    apply setIntegral_mono_on
    · exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    · exact hreal.mono_set hsub
    · exact measurableSet_Icc
    · intro u hu
      apply h
      · simpa [Complex.add_re, Complex.mul_re] using hw
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hconst : (∫ u in S, c) = 2*c := by
    simp [S, integral_const, Real.volume_Icc, show -w.im+1-(-w.im-1)=2 by ring]
  have hlarge : (∫ u in S, (J u).re) ≤ ∫ u in T, (J u).re :=
    setIntegral_mono_set hreal (ae_of_all _ hnonneg) (ae_of_all _ hsub)
  unfold averagedCos
  change c/V ≤ (↑(1/(2*V):ℝ) * ∫ u in T, J u).re
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change c/V ≤ 1/(2*V) * RCLike.re (∫ u in T, J u)
  rw [← integral_re hT]
  calc
    c/V = 1/(2*V)*(2*c) := by field_simp
    _ ≤ 1/(2*V)*(∫ u in T, (J u).re) :=
      mul_le_mul_of_nonneg_left ((hconst ▸ hsmall).trans hlarge) (by positivity)

open Complex.HadamardThreeLines

noncomputable def rieszProduct {ι : Type*} (P : Finset ι)
    (freq θ : ι → ℝ) (y : ℝ) : ℝ :=
  ∏ i ∈ P, (1+Real.cos (y*freq i+θ i))

theorem rieszProduct_bounds {ι : Type*} (P : Finset ι)
    (freq θ : ι → ℝ) (y : ℝ) :
    0 ≤ rieszProduct P freq θ y ∧ rieszProduct P freq θ y ≤ 2^P.card := by
  unfold rieszProduct
  constructor
  · exact Finset.prod_nonneg (fun i hi => by linarith [Real.neg_one_le_cos (y*freq i+θ i)])
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀
      (fun i hi => by linarith [Real.neg_one_le_cos (y*freq i+θ i)])
      (fun i hi => by linarith [Real.cos_le_one (y*freq i+θ i)])

/-- Boundary Riesz products are positive and bounded, then the actual
    three-lines theorem transfers that bound across the critical strip.
    The boundary transform identity is a separately explicit hypothesis. -/
theorem riesz_strip_bounds {ι : Type*} (P : Finset ι) (freq θ : ι → ℝ)
    (Φ : ℂ → ℂ) (V B : ℝ) (hV : 0 < V)
    (hd : DiffContOnCl ℂ Φ (verticalStrip (-1/2) (1/2)))
    (hB : ∀ z ∈ verticalClosedStrip (-1/2) (1/2), ‖Φ z‖ ≤ B)
    (hboundary : ∀ z : ℂ, (z.re = -1/2 ∨ z.re = 1/2) →
      (Φ z).re = rieszProduct P freq θ z.im *
      (averagedCos V ((z.im:ℂ)*Complex.I)).re)
    {z : ℂ} (hz : z ∈ verticalClosedStrip (-1/2) (1/2)) :
    0 ≤ (Φ z).re ∧ (Φ z).re ≤ (2^P.card : ℝ)*((4/Real.cos (1/2))/V) := by
  let C : ℝ := (2^P.card : ℝ)*((4/Real.cos (1/2))/V)
  have hb (w : ℂ) (hw : w.re = -1/2 ∨ w.re = 1/2) :
      0 ≤ (Φ w).re ∧ (Φ w).re ≤ C := by
    rw [hboundary w hw]
    have h := rieszProduct_bounds P freq θ w.im
    have hi := averagedCos_bounds V ((w.im:ℂ)*Complex.I) hV (by simp [Complex.mul_re])
    have hj := Complex.re_le_norm (averagedCos V ((w.im:ℂ)*Complex.I))
    exact ⟨mul_nonneg h.1 hi.1,
      mul_le_mul h.2 (hj.trans hi.2) hi.1 (by positivity)⟩
  constructor
  · exact strip_re_nonneg Φ (-1/2) (1/2) B (by norm_num) hd hB
      (fun w hw => (hb w (Or.inl hw)).1) (fun w hw => (hb w (Or.inr hw)).1) hz
  · let F : ℂ → ℂ := fun w => (C:ℂ)-Φ w
    have hF : DiffContOnCl ℂ F (verticalStrip (-1/2) (1/2)) := by
      exact diffContOnCl_const.sub hd
    have hFB : ∀ w ∈ verticalClosedStrip (-1/2) (1/2), ‖F w‖ ≤ |C|+B := by
      intro w hw
      exact (norm_sub_le _ _).trans (add_le_add (by simp) (hB w hw))
    have he (w : ℂ) (hw : w.re = -1/2 ∨ w.re = 1/2) : 0 ≤ (F w).re := by
      change 0 ≤ ((C:ℂ)-Φ w).re
      simp only [Complex.sub_re, Complex.ofReal_re]
      exact sub_nonneg.mpr (hb w hw).2
    have hp := strip_re_nonneg F (-1/2) (1/2) (|C|+B) (by norm_num)
      hF hFB (fun w hw => he w (Or.inl hw)) (fun w hw => he w (Or.inr hw)) hz
    change 0 ≤ ((C:ℂ)-Φ z).re at hp
    simp only [Complex.sub_re, Complex.ofReal_re] at hp
    exact sub_nonneg.mp hp

#print axioms riesz_strip_bounds

#print axioms average_integrable
#print axioms reciprocal_cos_uniform_positive
#print axioms averagedCos_bounds
#print axioms averagedCos_central_lower
#print axioms rieszProduct_bounds
end Nightfall.V21.Native
```


## BoundaryTransform.lean
```lean
import RieszKernel
open Set MeasureTheory ComplexConjugate
open scoped BigOperators
namespace Nightfall.V21.Native

noncomputable def stripTransform (g : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ t : ℝ, g t * Complex.exp (w*(t:ℂ))

theorem transform_conj_reflect (g : ℝ → ℂ) (a y : ℝ)
    (hg : ∀ t : ℝ, g (-t) = conj (g t)) :
    conj (stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I)) =
      stripTransform g ((-a:ℝ)+(y:ℂ)*Complex.I) := by
  unfold stripTransform
  rw [← integral_conj]
  rw [← integral_neg_eq_self (fun t : ℝ =>
    conj (g t * Complex.exp (((a:ℂ)+(y:ℂ)*Complex.I)*(t:ℂ))))]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [hg, ← Complex.exp_conj, map_mul, map_add]
  congr 2
  ring_nf <;> simp

/-- Boundary values really have equal real part, by Hermitian symmetry of
    the time-domain test. This uses the actual complex Lebesgue integral. -/
theorem transform_re_reflect (g : ℝ → ℂ) (a y : ℝ)
    (hg : ∀ t : ℝ, g (-t) = conj (g t)) :
    (stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I)).re =
      (stripTransform g ((-a:ℝ)+(y:ℂ)*Complex.I)).re := by
  have h := congrArg Complex.re (transform_conj_reflect g a y hg)
  simpa using h

theorem cosh_transform_identity (g : ℝ → ℂ) (a y : ℝ)
    (h₁ : Integrable (fun t : ℝ => g t * Complex.exp (((a:ℂ)+(y:ℂ)*Complex.I)*(t:ℂ))))
    (h₂ : Integrable (fun t : ℝ => g t * Complex.exp (((-a:ℝ)+(y:ℂ)*Complex.I)*(t:ℂ)))) :
    (∫ t : ℝ, g t * Complex.exp ((y:ℂ)*Complex.I*(t:ℂ)) * Complex.cosh ((a:ℂ)*(t:ℂ))) =
    (stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I) +
      stripTransform g ((-a:ℝ)+(y:ℂ)*Complex.I))/2 := by
  unfold stripTransform
  rw [← integral_add h₁ h₂, ← one_div_mul_eq_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hcos : Complex.cosh ((a:ℂ)*(t:ℂ)) =
    (Complex.exp ((a:ℂ)*(t:ℂ)) + Complex.exp (-((a:ℂ)*(t:ℂ))))/2 := by
    rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm, Complex.two_cosh]
  rw [hcos, show ((a:ℂ)+(y:ℂ)*Complex.I)*(t:ℂ) =
      (y:ℂ)*Complex.I*(t:ℂ)+(a:ℂ)*(t:ℂ) by ring,
    show ((-a:ℝ)+(y:ℂ)*Complex.I)*(t:ℂ) =
      (y:ℂ)*Complex.I*(t:ℂ)-((a:ℂ)*(t:ℂ)) by push_cast; ring,
    sub_eq_add_neg, Complex.exp_add, Complex.exp_add]
  ring

/-- The cosh factor in the v21 Riesz test cancels exactly at both strip edges.
    The Fourier identity for the translated sech-sinc sum remains separate,
    but neither the strip positivity nor the boundary reflection is assumed. -/
theorem sech_boundary_cancellation (g h : ℝ → ℂ) (y : ℝ)
    (hh : ∀ t : ℝ, h t = g t / Complex.cosh ((1/2:ℝ)*(t:ℂ)))
    (hsym : ∀ t : ℝ, h (-t) = conj (h t))
    (h₁ : Integrable (fun t : ℝ => h t * Complex.exp (((1/2:ℝ)+(y:ℂ)*Complex.I)*(t:ℂ))))
    (h₂ : Integrable (fun t : ℝ => h t * Complex.exp (((-(1/2):ℝ)+(y:ℂ)*Complex.I)*(t:ℂ)))) :
    (stripTransform h ((1/2:ℝ)+(y:ℂ)*Complex.I)).re =
      (stripTransform g ((y:ℂ)*Complex.I)).re ∧
    (stripTransform h ((-(1/2):ℝ)+(y:ℂ)*Complex.I)).re =
      (stripTransform g ((y:ℂ)*Complex.I)).re := by
  have hmid := cosh_transform_identity h (1/2) y h₁ h₂
  have hcancel : (∫ t : ℝ, h t * Complex.exp ((y:ℂ)*Complex.I*(t:ℂ)) *
      Complex.cosh ((1/2:ℝ)*(t:ℂ))) = stripTransform g ((y:ℂ)*Complex.I) := by
    unfold stripTransform
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hh]
    have hc : Complex.cosh ((1/2:ℝ)*(t:ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    field_simp
  rw [hcancel] at hmid
  have hreal := congrArg Complex.re hmid
  have href := transform_re_reflect h (1/2) y hsym
  change (stripTransform g ((y:ℂ)*Complex.I)).re =
    ((stripTransform h ((1/2:ℝ)+(y:ℂ)*Complex.I) +
      stripTransform h ((-(1/2):ℝ)+(y:ℂ)*Complex.I))/2).re at hreal
  rw [show ((2:ℂ)) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re] at hreal
  constructor <;> linarith

#print axioms transform_conj_reflect
#print axioms transform_re_reflect
#print axioms cosh_transform_identity
#print axioms sech_boundary_cancellation
end Nightfall.V21.Native
```


## CompactFilter.lean
```lean
import BoundaryTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace

open Set MeasureTheory intervalIntegral Filter
open scoped BigOperators Topology
namespace Nightfall.V21.Native

noncomputable def boxLaplace (b : ℝ) (w : ℂ) : ℂ :=
    ∫ t : ℝ in -b..b, Complex.exp (w*(t:ℂ))

/-- Exact bilateral Laplace transform of an interval, as used in the
    convolution-powered compact spectral filter. -/
theorem boxLaplace_eq (b : ℝ) (w : ℂ) (hw : w ≠ 0) :
    boxLaplace b w = 2*Complex.sinh ((b:ℂ)*w)/w := by
  unfold boxLaplace
  rw [integral_exp_mul_complex hw, Complex.two_sinh]
  congr 1 <;> push_cast <;> ring_nf

/-- High-frequency decay of the actual compact box transform in the whole
    strip. No restriction to the critical line is used. -/
theorem boxLaplace_decay (b : ℝ) (w : ℂ) (hb : 0 < b)
    (hw : |w.re| ≤ 1/2) (hy : w.im ≠ 0) :
    ‖boxLaplace b w‖ ≤ 2*Real.exp (b/2)/|w.im| := by
  have hnz : w ≠ 0 := by intro h; exact hy (by simp [h])
  unfold boxLaplace
  rw [integral_exp_mul_complex hnz, norm_div]
  have ha := abs_le.mp hw
  have h1 : ‖Complex.exp (w*(b:ℂ))‖ ≤ Real.exp (b/2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [ha.2]
  have h2 : ‖Complex.exp (w*((-b:ℝ):ℂ))‖ ≤ Real.exp (b/2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [ha.1]
  have h3 : ‖Complex.exp (w*(b:ℂ)) - Complex.exp (w*((-b:ℝ):ℂ))‖ ≤
      2*Real.exp (b/2) := by
    have h := (norm_sub_le _ _).trans (add_le_add h1 h2)
    linarith
  have hi : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  exact div_le_div₀ (by positivity) h3 (abs_pos.mpr hy) hi

/-- The sinc window is exactly the normalized average of the modulation
    exponentials. It is an integral equality, not a sampled numerical check. -/
theorem sinc_average_identity (V t : ℝ) (hV : 0 < V) :
    (↑(1/(2*V):ℝ):ℂ) *
      (∫ u : ℝ in -V..V, Complex.exp ((u:ℂ)*(t:ℂ)*Complex.I)) =
      (Real.sinc (V*t):ℂ) := by
  by_cases ht : t = 0
  · subst t
    simp [Real.sinc_zero, intervalIntegral.integral_const]
    field_simp [Complex.ofReal_ne_zero.mpr hV.ne'] <;> ring
  · have h : (∫ u : ℝ in -V..V, Complex.exp ((u:ℂ)*(t:ℂ)*Complex.I)) =
        (t⁻¹:ℝ) • (∫ u : ℝ in -(V*t)..V*t, Complex.exp ((u:ℂ)*Complex.I)) := by
      simpa [Complex.ofReal_mul, neg_mul] using
        (intervalIntegral.integral_comp_mul_right
          (a := -V) (b := V) (f := fun u : ℝ => Complex.exp ((u:ℂ)*Complex.I)) ht)
    rw [h, integral_exp_mul_I_eq_sin, Real.sinc_of_ne_zero (mul_ne_zero hV.ne' ht)]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hV.ne', Complex.ofReal_ne_zero.mpr ht] <;> norm_num <;> ring

/-- Exact dyadic summation constants of v21 Section 4. -/
theorem dyadic_tail_constants (q : ℝ) (hq : 0 ≤ q) (h : q ≤ 1/8) :
    (∑' n : ℕ, q^n) ≤ 8/7 ∧
    (∑' n : ℕ, ((n:ℝ)+1)*q^n) ≤ 64/49 := by
  have hlt : q < 1 := by linarith
  have hpos : 0 < 1-q := sub_pos.mpr hlt
  have hgeom := hasSum_geometric_of_lt_one hq hlt
  have hlin := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := q) (by rwa [Real.norm_of_nonneg hq])
  have hsum : HasSum (fun n : ℕ => ((n:ℝ)+1)*q^n)
      (q/(1-q)^2+(1-q)⁻¹) := by
    convert hlin.add hgeom using 1
    ext n
    ring
  constructor
  · rw [hgeom.tsum_eq]
    rw [← one_div]
    apply (div_le_iff₀ hpos).2
    linarith
  · rw [hsum.tsum_eq]
    have he : q/(1-q)^2+(1-q)⁻¹ = 1/(1-q)^2 := by
      field_simp
      ring
    rw [he]
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
    nlinarith [sq_nonneg (1-q-7/8)]

#print axioms boxLaplace_eq
#print axioms boxLaplace_decay
#print axioms sinc_average_identity
#print axioms dyadic_tail_constants
end Nightfall.V21.Native
```


## PlancherelFilter.lean
```lean
import CompactFilter

open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap
namespace Nightfall.V21.Native

/-- The L1 size of the Fourier transform of a self-convolution is precisely
    the original L2 energy. Uses Mathlib's actual convolution and Plancherel
    theorems, not an assumption about the transform. -/
theorem schwartz_convolution_fourier_L1 (g : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, ‖𝓕 ((g : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : ℝ → ℂ)) ξ‖) =
      ∫ t : ℝ, ‖g t‖^2 := by
  calc
    _ = ∫ ξ : ℝ, ‖𝓕 g ξ‖^2 := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [Real.fourier_mul_convolution_eq g.integrable g.integrable, norm_mul, pow_two]
      rw [SchwartzMap.fourier_coe]
    _ = _ := SchwartzMap.integral_norm_sq_fourier g

/-- On a compact support of half-width δ/2, exponential tilting is
    bounded in energy by the exact factor exp(δ/2), for |a|≤1/2. -/
theorem tilted_schwartz_energy (g G : 𝓢(ℝ, ℂ)) (δ a : ℝ)
    (hδ : 0 ≤ δ) (ha : |a| ≤ 1/2)
    (hG : ∀ t, G t = (Real.exp (a*t):ℂ)*g t)
    (hSupp : ∀ t, g t ≠ 0 → |t| ≤ δ/2) :
    (∫ t : ℝ, ‖G t‖^2) ≤ Real.exp (δ/2)*(∫ t : ℝ, ‖g t‖^2) := by
  have hi : Integrable (fun t : ℝ => ‖G t‖^2) := (G.memLp 2 volume).integrable_norm_pow (by decide)
  have hj : Integrable (fun t : ℝ => ‖g t‖^2) := (g.memLp 2 volume).integrable_norm_pow (by decide)
  rw [← integral_const_mul]
  apply integral_mono hi (hj.const_mul _) 
  intro t
  change ‖G t‖^2 ≤ Real.exp (δ/2)*‖g t‖^2
  by_cases hz : g t = 0
  · simp [hG, hz]
  have h := hSupp t hz
  have hmul : a*t ≤ δ/4 := by
    calc
      a*t ≤ |a*t| := le_abs_self _
      _ = |a| * |t| := abs_mul _ _
      _ ≤ (1/2)*(δ/2) := mul_le_mul ha h (abs_nonneg _) (by norm_num)
      _ = δ/4 := by ring
  have hexp : Real.exp (a*t)^2 ≤ Real.exp (δ/2) := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

/-- Exact normalized transform energy bound for the smooth version of v21's
    half-filter. Ordinary mathematical Fourier frequency has the usual
    separate 2π change of variables. -/
theorem tilted_convolution_L1 (g G : 𝓢(ℝ, ℂ)) (δ a : ℝ)
    (hδ : 0 ≤ δ) (ha : |a| ≤ 1/2)
    (hG : ∀ t, G t = (Real.exp (a*t):ℂ)*g t)
    (hSupp : ∀ t, g t ≠ 0 → |t| ≤ δ/2) :
    (∫ ξ : ℝ, ‖𝓕 ((G : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (G : ℝ → ℂ)) ξ‖) ≤
      Real.exp (δ/2)*(∫ t : ℝ, ‖g t‖^2) := by
  rw [schwartz_convolution_fourier_L1 G]
  exact tilted_schwartz_energy g G δ a hδ ha hG hSupp

#print axioms schwartz_convolution_fourier_L1
#print axioms tilted_schwartz_energy
#print axioms tilted_convolution_L1
end Nightfall.V21.Native
```


## WindowTails.lean
```lean
import PlancherelFilter
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace Nightfall.V21.Native

/-- Exact majorant for a summed dyadic tail. The shell-count input is
    multiplied by the filter's decay, then the infinite tail itself is
    proved summable. -/
theorem dyadic_shell_tail_bound (mass : ℕ → ℝ) (C L q : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hq : 0 ≤ q) (hql : q ≤ 1/8)
    (hm : ∀ j, 0 ≤ mass j)
    (hb : ∀ j, mass j ≤ C*(L*q^j + ((j:ℝ)+1)*q^j*Real.log 2)) :
    Summable mass ∧ (∑' j, mass j) ≤ C*(L*(8/7) + (64/49)*Real.log 2) := by
  have hq1 : q < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one hq hq1
  have hl := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := q) (by rwa [Real.norm_of_nonneg hq])
  have hsum : HasSum (fun j : ℕ => ((j:ℝ)+1)*q^j)
      (q/(1-q)^2+(1-q)⁻¹) := by
    convert hl.add hg using 1
    ext n
    ring
  have hbound : Summable (fun j : ℕ => C*(L*q^j+((j:ℝ)+1)*q^j*Real.log 2)) :=
    ((hg.summable.mul_left L).add (hsum.summable.mul_right (Real.log 2))).mul_left C
  have hs : Summable mass := Summable.of_nonneg_of_le hm hb hbound
  refine ⟨hs, ?_⟩
  have ht := hs.tsum_le_tsum hb hbound
  rw [tsum_mul_left, (hg.summable.mul_left L).tsum_add
    (hsum.summable.mul_right (Real.log 2)), tsum_mul_left, tsum_mul_right] at ht
  obtain ⟨h1,h2⟩ := dyadic_tail_constants q hq hql
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 hL)
    (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by norm_num)))) hC)

/-- The positive-time logarithmic zero-count growth is harmless against a
    log-log window of sufficient width. This version exposes the actual
    reciprocal kernel normalizing 1/V factor. -/
theorem normalized_loglog_tail (A k : ℝ) (hA : 0 < A) (h : 1 < k*A) :
    Tendsto (fun U : ℝ =>
      Real.exp (-k*(A*Real.log (Real.log U))) * Real.log U /
      (A*Real.log (Real.log U))) atTop (𝓝 0) := by
  have htop : Tendsto (fun U : ℝ => A*Real.log (Real.log U)) atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hA
    exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hz := loglog_tail_tendsto_zero A k h
  simpa [div_eq_mul_inv] using hz.mul htop.inv_tendsto_atTop

#print axioms dyadic_shell_tail_bound
#print axioms normalized_loglog_tail
end Nightfall.V21.Native
```


## UniformMenu.lean
```lean
import WindowTails

open Set Finset
open scoped BigOperators
namespace Nightfall.V21.Native

/-- The same finite comparison menu serves every point on a compact
    coefficient set. This proves the compactness step of v21 §10.1;
    neither a countable cover nor a coefficient-dependent menu is left. -/
theorem uniform_finite_menu {X ι : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K)
    (f : ι → X → ℝ) (threshold : X → ℝ)
    (hf : ∀ i, Continuous (f i))
    (ht : Continuous threshold)
    (hnonneg : ∀ i x, x ∈ K → 0 ≤ f i x)
    (hpointwise : ∀ x ∈ K, ∃ s : Finset ι, threshold x < ∑ i ∈ s, f i x) :
    ∃ S : Finset ι, ∀ x ∈ K, threshold x < ∑ i ∈ S, f i x := by
  classical
  let U : Finset ι → Set X := fun s => {x | threshold x < ∑ i ∈ s, f i x}
  have ho (s : Finset ι) : IsOpen (U s) := isOpen_lt ht (continuous_finsetSum _ (fun i _ => hf i))
  have hcover : K ⊆ ⋃ s, U s := by
    intro x hx
    obtain ⟨s,hs⟩ := hpointwise x hx
    exact mem_iUnion.mpr ⟨s,hs⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U ho hcover
  refine ⟨T.biUnion id, ?_⟩
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp (hT hx)
  refine (show threshold x < ∑ i ∈ s, f i x from hm).trans_le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_biUnion_of_mem id hs) (fun i _ _ => hnonneg i x hx)

/-- Full uniformity for diverging continuous nonnegative prime signals
    follows from the finite-cover theorem (unboundedness is the arithmetic
    part, and is explicit here). -/
theorem uniform_menu_of_unbounded {X ι : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K)
    (f : ι → X → ℝ) (C : X → ℝ) (M : ℝ)
    (hf : ∀ i, Continuous (f i)) (hC : Continuous C)
    (hnonneg : ∀ i x, x ∈ K → 0 ≤ f i x)
    (hdiv : ∀ x ∈ K, ∀ L : ℝ, ∃ S : Finset ι, L < ∑ i ∈ S, f i x) :
    ∃ S : Finset ι, ∀ x ∈ K, |C x|+M < ∑ i ∈ S, f i x := by
  exact uniform_finite_menu K hK f (fun x => |C x|+M) hf
    (hC.abs.add continuous_const) hnonneg (fun x hx => hdiv x hx _)

#print axioms uniform_finite_menu
#print axioms uniform_menu_of_unbounded
end Nightfall.V21.Native
```


## Audit.lean
```lean
import Frame
import Moments
import SpectralBridge
import AnalyticKernel
import InfiniteMoments
import Recovery
import Endpoints
import TailLimits
import RieszKernel
import BoundaryTransform
import CompactFilter
import PlancherelFilter
import WindowTails
import UniformMenu

#print axioms Nightfall.V21.paired_coefficient
#print axioms Nightfall.V21.one_row_outside
#print axioms Nightfall.V21.weighted_mass_bound
#print axioms Nightfall.V21.frame_mass
#print axioms Nightfall.V21.half_distance_unique
#print axioms Nightfall.V21.two_sided_mass
#print axioms Nightfall.V21.paired_frame
#print axioms Nightfall.V21.reciprocal_re_positive
#print axioms Nightfall.V21.two_sided_occurrences
#print axioms Nightfall.V21.prime_weight
#print axioms Nightfall.V21.two_phase_signal
#print axioms Nightfall.V21.Moments.weighted_moment_cs
#print axioms Nightfall.V21.Moments.moment_interpolation
#print axioms Nightfall.V21.Moments.fourth_aggregation
#print axioms Nightfall.V21.Moments.first_mass_lower
#print axioms Nightfall.V21.Moments.balanced_conductor
#print axioms Nightfall.V21.Moments.sym_four_trace
#print axioms Nightfall.V21.Native.region_subset_ball
#print axioms Nightfall.V21.Native.finite_window_support
#print axioms Nightfall.V21.Native.mem_window_iff
#print axioms Nightfall.V21.Native.window_in_region
#print axioms Nightfall.V21.Native.positiveMass_nonneg
#print axioms Nightfall.V21.Native.negativeMass_nonneg
#print axioms Nightfall.V21.Native.mass_identity
#print axioms Nightfall.V21.Native.probe_le_positiveMass
#print axioms Nightfall.V21.Native.probe_ge_negativeMass
#print axioms Nightfall.V21.Native.two_phase_window
#print axioms Nightfall.V21.Native.meromorphic_asymmetric_window
#print axioms Nightfall.V21.Native.reciprocal_cos_positive
#print axioms Nightfall.V21.Native.local_eq_global
#print axioms Nightfall.V21.Native.truncate_formula
#print axioms Nightfall.V21.Native.globalCombination_eq_on_window
#print axioms Nightfall.V21.Native.asymmetric_from_global
#print axioms Nightfall.V21.Native.cos_re_exact
#print axioms Nightfall.V21.Native.cos_half_positive
#print axioms Nightfall.V21.Native.cosh_exp_lower
#print axioms Nightfall.V21.Native.cos_half_bound
#print axioms Nightfall.V21.Native.reciprocal_cos_exp_bound
#print axioms Nightfall.V21.Native.averagedCos_re_nonneg
#print axioms Nightfall.V21.Native.strip_re_nonneg
#print axioms Nightfall.V21.Moments.infinite_weighted_moment_cs
#print axioms Nightfall.V21.Moments.infinite_moment_interpolation
#print axioms Nightfall.V21.Moments.infinite_first_mass_lower
#print axioms Nightfall.V21.Moments.infinite_omitted_second
#print axioms Nightfall.V21.Native.product_window_divisor
#print axioms Nightfall.V21.Native.window_decoder_unique
#print axioms Nightfall.V21.Native.prime_weight_comparison
#print axioms Nightfall.V21.Native.prime_menu_from_moments
#print axioms Nightfall.V21.Native.globalComplexCombination_eq_on_window
#print axioms Nightfall.V21.Native.truncate_complex_formula
#print axioms Nightfall.V21.Native.frame_from_global
#print axioms Nightfall.V21.Native.integer_combination_sub
#print axioms Nightfall.V21.Native.actual_window_decoder_unique
#print axioms Nightfall.V21.Native.asymmetric_from_moment_menu
#print axioms Nightfall.V21.Native.integrable_exp_abs_half
#print axioms Nightfall.V21.Native.integral_exp_abs_half
#print axioms Nightfall.V21.Native.shifted_exp_abs_bound
#print axioms Nightfall.V21.Native.averagedCos_norm_bound
#print axioms Nightfall.V21.Native.loglog_tail_tendsto_zero
#print axioms Nightfall.V21.Native.reciprocal_cos_continuous
#print axioms Nightfall.V21.Native.average_integrable
#print axioms Nightfall.V21.Native.reciprocal_cos_uniform_positive
#print axioms Nightfall.V21.Native.averagedCos_bounds
#print axioms Nightfall.V21.Native.averagedCos_central_lower
#print axioms Nightfall.V21.Native.rieszProduct_bounds
#print axioms Nightfall.V21.Native.riesz_strip_bounds
#print axioms Nightfall.V21.Native.transform_conj_reflect
#print axioms Nightfall.V21.Native.transform_re_reflect
#print axioms Nightfall.V21.Native.cosh_transform_identity
#print axioms Nightfall.V21.Native.sech_boundary_cancellation
#print axioms Nightfall.V21.Native.boxLaplace_eq
#print axioms Nightfall.V21.Native.boxLaplace_decay
#print axioms Nightfall.V21.Native.sinc_average_identity
#print axioms Nightfall.V21.Native.dyadic_tail_constants
#print axioms Nightfall.V21.Native.schwartz_convolution_fourier_L1
#print axioms Nightfall.V21.Native.tilted_schwartz_energy
#print axioms Nightfall.V21.Native.tilted_convolution_L1
#print axioms Nightfall.V21.Native.dyadic_shell_tail_bound
#print axioms Nightfall.V21.Native.normalized_loglog_tail
#print axioms Nightfall.V21.Native.uniform_finite_menu
#print axioms Nightfall.V21.Native.uniform_menu_of_unbounded
```


## Reproduction script
```bash
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to a built checkout of Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612}"
test "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version | grep '4.34.1'
export LEAN_PATH="$PWD:$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
mkdir -p replay
while read -r m; do
  lean -j2 -o "$m.olean" "$m.lean" > "replay/$m.build.log" 2>&1
  leanchecker "$m" > "replay/$m.kernel.log" 2>&1
  echo "PASS $m"
done < MODULES.txt
lean -j2 -o Audit.olean Audit.lean > replay/Audit.build.log 2>&1
leanchecker Audit > replay/Audit.kernel.log 2>&1
python3 - <<'PY'
from pathlib import Path
import re
s=Path('replay/Audit.build.log').read_text()
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s)
expected={line.split('\t')[1] for line in Path('ENDPOINTS.tsv').read_text().splitlines()[1:]}
assert len(reports)==len(expected)==81
assert {name for name,_ in reports}==expected
for name,ax in reports:
    assert set(re.split(r'\s*,\s*',ax))-{'propext','Classical.choice','Quot.sound',''}==set(),(name,ax)
assert 'sorryAx' not in s and 'error:' not in s
print('PASS all 81 theorem axiom reports')
PY
```
