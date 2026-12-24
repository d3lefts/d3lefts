import RCCompat
import Nightfall.RCPP.InitialFormsDim
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.Polynomial.Roots

/-!
# For linear codes on cones the certificate ideals are homogeneous

If the code coordinates are linear forms and the message set is a cone, every `J_r` is
closed under homogeneous components. Then initial forms are the homogeneous parts, and the
multiplicativity of the certified series holds for `γ_r = dim (J_r)_r` (RESULTS_M1 Thm 2.1).
-/

open MvPolynomial Nightfall.Composition Nightfall.Calculus Nightfall.Recoverability Module

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type} [Field K]

/-- Closed under homogeneous components. -/
def HomClosed {σ : Type} (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I

/-- A cone: closed under scalar multiples. -/
def IsCone {ι : Type} (Y : Set (ι → K)) : Prop := ∀ y ∈ Y, ∀ t : K, t • y ∈ Y

section Cone

variable [DecidableEq K]

theorem homClosed_vanishingIdeal [Infinite K] {ι : Type} {Y : Set (ι → K)} (hY : IsCone Y) :
    HomClosed (vanishingIdeal Y) := by
  classical
  intro f hf n
  rw [mem_vanishingIdeal] at hf ⊢
  intro y hy
  set N := f.totalDegree
  let Q : Polynomial K := ∑ m ∈ Finset.range (N + 1),
    Polynomial.C (eval y (homogeneousComponent m f)) * Polynomial.X ^ m
  have hQ : Q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    have : ∑ m ∈ Finset.range (N + 1), eval y (homogeneousComponent m f) * t ^ m =
        eval (t • y) f := by
      conv_rhs => rw [← sum_homogeneousComponent f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(homogeneousComponent_isHomogeneous m f).eval_smul, mul_comm]
    rw [this]; exact hf _ (hY y hy t)
  by_cases hn : n ≤ N
  · have := congrArg (fun p : Polynomial K => p.coeff n) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    simpa [Finset.mem_range, Nat.lt_succ_iff.mpr hn] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem hamming_smul_le {ι : Type} [Fintype ι] (t : K) (x y : ι → K) :
    hamming (t • x) (t • y) ≤ hamming x y := by
  unfold hamming
  apply Finset.sum_le_sum
  intro i _
  by_cases h : x i = y i
  · simp [h]
  · simp only [h, ite_false]; split_ifs <;> omega

theorem isCone_editChain {ι : Type} [Fintype ι] {Y : Set (ι → K)} (hY : IsCone Y) (r : ℕ) :
    IsCone (editChain Y r) := by
  cases r with
  | zero => intro y hy; exact absurd hy (by simp [editChain])
  | succ s =>
    rintro x ⟨y, hy, hxy⟩ t
    exact ⟨t • y, hY y hy t, le_trans (hamming_smul_le t x y) hxy⟩

theorem isCone_encode_image {ι σ : Type} (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) {A : Set (σ → K)} (hA : IsCone A) :
    IsCone (encode φ '' A) := by
  rintro _ ⟨a, ha, rfl⟩ t
  refine ⟨t • a, hA a ha t, ?_⟩
  funext i
  simp only [encode, Pi.smul_apply, smul_eq_mul]
  rw [(hφ i).eval_smul, pow_one]

theorem isCone_prodSet {σ τ : Type} {A : Set (σ → K)} {B : Set (τ → K)} (hA : IsCone A)
    (hB : IsCone B) : IsCone (prodSet A B) := by
  rintro x ⟨hx1, hx2⟩ t
  exact ⟨hA _ hx1 t, hB _ hx2 t⟩

end Cone

section Map

attribute [local instance] MvPolynomial.gradedAlgebra

theorem homClosed_map_aeval {ι σ : Type} (φ : ι → MvPolynomial σ K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) {I : Ideal (MvPolynomial ι K)} (hI : HomClosed I) :
    HomClosed (Ideal.map (aeval φ) I) := by
  classical
  set H : Set (MvPolynomial ι K) := {g | ∃ f ∈ I, ∃ n, g = homogeneousComponent n f}
  have hspan : I = Ideal.span H := by
    apply le_antisymm
    · intro f hf
      rw [← sum_homogeneousComponent f]
      exact Ideal.sum_mem _ fun n _ => Ideal.subset_span ⟨f, hf, n, rfl⟩
    · rw [Ideal.span_le]
      rintro g ⟨f, hf, n, rfl⟩
      exact hI f hf n
  have hhom : (Ideal.map (aeval φ) I).IsHomogeneous (homogeneousSubmodule σ K) := by
    rw [hspan, Ideal.map_span]
    apply Ideal.homogeneous_span
    rintro _ ⟨g, ⟨f, _, n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    have := (homogeneousComponent_isHomogeneous n f).aeval φ hφ
    rw [one_mul] at this
    exact this
  intro f hf n
  exact homogeneousComponent_mem_of_mem hhom hf n

end Map

section Series

variable {σ' τ' ι κ : Type} [Fintype ι] [Fintype κ]

theorem homClosed_obstruction [DecidableEq K] [Infinite K] (φ : ι → MvPolynomial σ' K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) {A : Set (σ' → K)} (hA : IsCone A) (r : ℕ) :
    HomClosed (obstruction φ A r) :=
  homClosed_map_aeval φ hφ
    (homClosed_vanishingIdeal (isCone_editChain (isCone_encode_image φ hφ hA) r))

theorem blockCode_isHomogeneous (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (hψ : ∀ j, (ψ j).IsHomogeneous 1) :
    ∀ k, (blockCode φ ψ k).IsHomogeneous 1 := by
  rintro (i | j)
  · exact (hφ i).rename_isHomogeneous
  · exact (hψ j).rename_isHomogeneous

/-- The transverse degree-`r` part `(J_r)_r`. -/
noncomputable def topPart {σ : Type} (I : Ideal (MvPolynomial σ K)) (r : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  I.restrictScalars K ⊓ homogeneousSubmodule σ K r

theorem finrank_topPart {σ : Type} {I : Ideal (MvPolynomial σ K)} (hI : HomClosed I) (r : ℕ) :
    finrank K (topPart I r) = finrank K (initForms r I) :=
  congrArg (fun S : Submodule K (MvPolynomial σ K) => finrank K S)
    (initForms_eq_homogeneousPart hI).symm

/-- **RCPP Theorem 2.1.** For linear codes (coordinates linear forms) on cones, over an
infinite field, with finitely many message variables,
`γ_r(A × B) = Σ_{i ≤ r} γ_i(A) γ_{r-i}(B)` where `γ_r = dim (J_r)_r`:
the certified series `Γ(t) = Σ γ_r t^r` is multiplicative under block products. -/
theorem finrank_topPart_obstruction_block [DecidableEq K] [Infinite K] [Finite σ'] [Finite τ']
    (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (hφa : IsAffineCode φ) (hψa : IsAffineCode ψ)
    (hφ : ∀ i, (φ i).IsHomogeneous 1) (hψ : ∀ j, (ψ j).IsHomogeneous 1)
    {A : Set (σ' → K)} {B : Set (τ' → K)} (hA : IsCone A) (hB : IsCone B)
    (hA0 : (0 : σ' → K) ∈ A) (hB0 : (0 : τ' → K) ∈ B) (r : ℕ) :
    finrank K (topPart (obstruction (blockCode φ ψ) (prodSet A B) r) r) =
      ∑ i ∈ Finset.range (r + 1),
        finrank K (topPart (obstruction φ A i) i) *
          finrank K (topPart (obstruction ψ B (r - i)) (r - i)) := by
  rw [finrank_topPart (homClosed_obstruction (blockCode φ ψ) (blockCode_isHomogeneous φ ψ hφ hψ)
    (isCone_prodSet hA hB) r)]
  rw [finrank_initForms_obstruction_block φ ψ hφa hψa hA0 hB0 r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_topPart (homClosed_obstruction φ hφ hA i),
    finrank_topPart (homClosed_obstruction ψ hψ hB (r - i))]

end Series

end Nightfall.RCPP
