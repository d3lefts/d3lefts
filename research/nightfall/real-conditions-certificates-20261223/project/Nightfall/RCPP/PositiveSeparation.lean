import Nightfall.RCPP.ParityRealization
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Positive realization and conditioning (RCPP Section 4, general form)

A feature map `φ : X → V` realizes finitely supported weights on `X` as vectors
`Σ a_p φ(x_p)`. Three things are proved, with no code and no edit arrangement.

* **Exposed-face separation.** If a linear functional `ℓ` vanishes on `φ(A)` and is `≥ 0` on
  `φ(Z)`, every positive representation by points of `Z` of a vector that has a signed
  representation by points of `A` puts all its mass on `Z ∩ {ℓ ∘ φ = 0}`.
* **Robust form.** If the two vectors differ by at most `ε` under `ℓ`, the positive side has
  `Σ b_q ℓ(φ w_q) ≤ ε`, and (Markov) the mass on `{ℓ(φ w) ≥ δ}` is at most `ε / δ`.
* **Odd degrees.** For a feature map that is odd (`φ(-x) = -φ(x)`) on a symmetric set `Z`,
  every signed combination of `φ(Z)` is a positive one: the positive cone equals the span.

With `φ(x) = x^{⊗2m}` (tested on `ℓ = ψ^{2m}`, `ψ` vanishing on `D`) the first item is
`even_moment_support`; with `φ(x) = x^{⊗(2m+1)}` the last gives the odd half of the parity law.
-/

open Finset

namespace Nightfall.RCPP

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {X V : Type*} [AddCommGroup V] [Module K V]

/-- **Exposed-face separation.** -/
theorem face_support {ι κ : Type*} (φ : X → V) (ℓ : V →ₗ[K] K) (s : Finset ι) (t : Finset κ)
    (x : ι → X) (w : κ → X) (a : ι → K) (b : κ → K) (hb : ∀ q ∈ t, 0 ≤ b q)
    (hA : ∀ p ∈ s, ℓ (φ (x p)) = 0) (hZ : ∀ q ∈ t, 0 ≤ ℓ (φ (w q)))
    (heq : ∑ p ∈ s, a p • φ (x p) = ∑ q ∈ t, b q • φ (w q)) :
    ∀ q ∈ t, 0 < b q → ℓ (φ (w q)) = 0 := by
  intro q hq hbq
  have hsum : ∑ q ∈ t, b q * ℓ (φ (w q)) = 0 := by
    have := congrArg ℓ heq
    simp only [map_sum, map_smul, smul_eq_mul] at this
    rw [← this]
    exact sum_eq_zero fun p hp => by rw [hA p hp, mul_zero]
  have hnn : ∀ q ∈ t, 0 ≤ b q * ℓ (φ (w q)) := fun q hq => mul_nonneg (hb q hq) (hZ q hq)
  have := (sum_eq_zero_iff_of_nonneg hnn).mp hsum q hq
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt hbq)
  · exact h

/-- **Robust separation.** An `ε`-approximate match under `ℓ` bounds the positive side's
`ℓ`-mass by `ε`. -/
theorem face_robust {ι κ : Type*} (φ : X → V) (ℓ : V →ₗ[K] K) (s : Finset ι) (t : Finset κ)
    (x : ι → X) (w : κ → X) (a : ι → K) (b : κ → K) (ε : K)
    (hA : ∀ p ∈ s, ℓ (φ (x p)) = 0)
    (happrox : |ℓ (∑ q ∈ t, b q • φ (w q) - ∑ p ∈ s, a p • φ (x p))| ≤ ε) :
    ∑ q ∈ t, b q * ℓ (φ (w q)) ≤ ε := by
  have hleft : ℓ (∑ p ∈ s, a p • φ (x p)) = 0 := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_eq_zero fun p hp => by rw [hA p hp, mul_zero]
  rw [map_sub, hleft, sub_zero] at happrox
  have := (le_abs_self _).trans happrox
  simpa only [map_sum, map_smul, smul_eq_mul] using this

/-- **Markov form.** The positive mass where `ℓ ∘ φ ≥ δ` is at most `ε / δ`. -/
theorem face_markov {ι κ : Type*} (φ : X → V) (ℓ : V →ₗ[K] K) (s : Finset ι) (t : Finset κ)
    (x : ι → X) (w : κ → X) (a : ι → K) (b : κ → K) (hb : ∀ q ∈ t, 0 ≤ b q) (ε δ : K)
    (hδ : 0 < δ) (hA : ∀ p ∈ s, ℓ (φ (x p)) = 0) (hZ : ∀ q ∈ t, 0 ≤ ℓ (φ (w q)))
    (happrox : |ℓ (∑ q ∈ t, b q • φ (w q) - ∑ p ∈ s, a p • φ (x p))| ≤ ε) :
    ∑ q ∈ t with δ ≤ ℓ (φ (w q)), b q ≤ ε / δ := by
  rw [le_div_iff₀ hδ]
  calc (∑ q ∈ t with δ ≤ ℓ (φ (w q)), b q) * δ
      = ∑ q ∈ t with δ ≤ ℓ (φ (w q)), b q * δ := by rw [sum_mul]
    _ ≤ ∑ q ∈ t with δ ≤ ℓ (φ (w q)), b q * ℓ (φ (w q)) := by
        refine sum_le_sum fun q hq => ?_
        rw [mem_filter] at hq
        exact mul_le_mul_of_nonneg_left hq.2 (hb q hq.1)
    _ ≤ ∑ q ∈ t, b q * ℓ (φ (w q)) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
          mul_nonneg (hb q hq) (hZ q hq)
    _ ≤ ε := face_robust φ ℓ s t x w a b ε hA happrox

/-- **Odd features on symmetric sets.** Every signed combination of `φ(Z)` is a nonnegative one,
when `Z` is closed under negation and `φ(-z) = -φ(z)`. -/
theorem odd_signed_eq_positive {κ : Type*} [Neg X] (φ : X → V) (hodd : ∀ z, φ (-z) = -φ z)
    (t : Finset κ) (w : κ → X) (b : κ → K) :
    ∃ w' : κ → X, ∃ b' : κ → K, (∀ q, 0 ≤ b' q) ∧ (∀ q, w' q = w q ∨ w' q = -w q) ∧
      ∑ q ∈ t, b q • φ (w q) = ∑ q ∈ t, b' q • φ (w' q) := by
  classical
  refine ⟨fun q => if 0 ≤ b q then w q else -w q, fun q => |b q|, fun q => abs_nonneg _,
    fun q => by by_cases h : 0 ≤ b q <;> simp [h], ?_⟩
  refine sum_congr rfl fun q _ => ?_
  by_cases h : 0 ≤ b q
  · simp [h, abs_of_nonneg h]
  · push Not at h
    simp only [show ¬ (0 ≤ b q) from not_le.mpr h, ite_false, hodd, abs_of_neg h, smul_neg,
      neg_smul, neg_neg]

section EvenRobust

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- **Robust even-moment certification.** Let `ψ` vanish on `D`. If a signed law on `D` and a
positive law on any points match the `2j`-th moment along `ψ` up to `ε`, then the positive law has
`E[ψ^{2j}] ≤ ε`, and its mass where `|ψ| ≥ δ` (that is, `ψ^{2j} ≥ δ^{2j}`) is at most
`ε / δ^{2j}`. -/
theorem even_moment_robust {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → W) (w : κ → W)
    (a : ι → K) (b : κ → K) (hb : ∀ q ∈ t, 0 ≤ b q) (D : Submodule K W)
    (hx : ∀ p ∈ s, x p ∈ D) (ψ : Module.Dual K W) (hψ : ∀ v ∈ D, ψ v = 0) {j : ℕ} (hj : 0 < j)
    (ε δ : K) (hδ : 0 < δ)
    (happrox : |∑ q ∈ t, b q * (ψ (w q)) ^ (2 * j) - ∑ p ∈ s, a p * (ψ (x p)) ^ (2 * j)| ≤ ε) :
    ∑ q ∈ t, b q * (ψ (w q)) ^ (2 * j) ≤ ε ∧
      ∑ q ∈ t with δ ^ (2 * j) ≤ (ψ (w q)) ^ (2 * j), b q ≤ ε / δ ^ (2 * j) := by
  set φ : W → K := fun v => (ψ v) ^ (2 * j)
  have hA : ∀ p ∈ s, (LinearMap.id : K →ₗ[K] K) (φ (x p)) = 0 := by
    intro p hp
    simp only [φ, LinearMap.id_apply, hψ _ (hx p hp), zero_pow (by omega : 2 * j ≠ 0)]
  have hZ : ∀ q ∈ t, 0 ≤ (LinearMap.id : K →ₗ[K] K) (φ (w q)) := by
    intro q _
    simp only [φ, LinearMap.id_apply, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have happ' : |(LinearMap.id : K →ₗ[K] K) (∑ q ∈ t, b q • φ (w q) - ∑ p ∈ s, a p • φ (x p))|
      ≤ ε := by simpa [φ, smul_eq_mul] using happrox
  refine ⟨?_, ?_⟩
  · simpa [φ] using face_robust φ LinearMap.id s t x w a b ε hA happ'
  · have := face_markov φ LinearMap.id s t x w a b hb ε (δ ^ (2 * j)) (pow_pos hδ _) hA hZ happ'
    simpa [φ] using this

end EvenRobust

end Nightfall.RCPP
