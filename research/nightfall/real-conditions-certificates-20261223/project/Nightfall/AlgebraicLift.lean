import Nightfall.Evaluation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Polynomial
namespace Nightfall.Recoverability
variable {K L I : Type*} [Field K] [Field L] [Fintype I] [DecidableEq I]

/-- Coefficients of the explicit linear readout, in the original field. -/
noncomputable def readout {p : ℕ} (J : Finset I) (t : I → K) (j : Fin p) :
    MvPolynomial I K :=
  ∑ i ∈ J, MvPolynomial.C ((Lagrange.basis J t i).coeff j.val) * MvPolynomial.X i

theorem eval_readout {p : ℕ} (J : Finset I) (t z : I → K) (j : Fin p) :
    MvPolynomial.eval z (readout J t j) = interpolateCoeffs p J t z j := by
  classical
  simp [readout, interpolateCoeffs, Lagrange.interpolate_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_comm]

noncomputable def evalSubst {A B : Type*} (q : A → MvPolynomial B K)
    (g : MvPolynomial A K) : MvPolynomial B K :=
  MvPolynomial.eval₂ MvPolynomial.C q g

theorem eval_evalSubst {A B : Type*} (q : A → MvPolynomial B K)
    (g : MvPolynomial A K) (z : B → K) :
    MvPolynomial.eval z (evalSubst q g) =
      MvPolynomial.eval (fun j => MvPolynomial.eval z (q j)) g := by
  unfold evalSubst
  rw [MvPolynomial.eval₂_comp_left (MvPolynomial.eval z)]
  congr 1
  ext c
  simp

/-- The cylinder equations include the base equations AND the retained
    residuals. A projection alone would discard the latter. -/
noncomputable def cylinderPolynomial {p : ℕ} {A : Type*} [Fintype A]
    (g : A → MvPolynomial (Fin p) K) (S J : Finset I) (t : I → K)
    (i : A ⊕ I) : MvPolynomial I K :=
  match i with
  | Sum.inl a => evalSubst (readout J t) (g a)
  | Sum.inr k => if k ∈ S then 0 else MvPolynomial.X k -
      ∑ j : Fin p, MvPolynomial.C (t k ^ (j : ℕ)) * readout J t j

def zeroSet {A B : Type*} (g : A → MvPolynomial B K) : Set (B → K) :=
  {a | ∀ i, MvPolynomial.eval a (g i) = 0}

theorem cylinder_polynomial_iff {p : ℕ} {A : Type*} [Fintype A]
    (g : A → MvPolynomial (Fin p) K) (S J : Finset I) (t : I → K)
    (ht : Function.Injective t) (hJ : J.card = p)
    (hret : ∀ i ∈ J, i ∉ S) (z : I → K) :
    z ∈ EditCylinder (evaluateCode t) (zeroSet g) (S : Set I) ↔
      z ∈ zeroSet (cylinderPolynomial g S J t) := by
  classical
  let R := retainedInterpolation t ht (S : Set I) J hJ hret
  rw [cylinder_iff _ _ _ R]
  change (_ ∧ _) ↔ ∀ i, MvPolynomial.eval z (cylinderPolynomial g S J t i) = 0
  constructor
  · rintro ⟨hg,he⟩ i
    cases i with
    | inl a =>
      simpa [cylinderPolynomial, eval_evalSubst, eval_readout, R, retainedInterpolation] using hg a
    | inr k =>
      by_cases hk : k ∈ S
      · simp [cylinderPolynomial, hk]
      · simpa [cylinderPolynomial, hk, eval_readout, evaluateCode, R,
          retainedInterpolation, mul_comm, sub_eq_zero] using he k hk
  · intro h
    constructor
    · intro a
      simpa [cylinderPolynomial, eval_evalSubst, eval_readout, R, retainedInterpolation] using h (Sum.inl a)
    · intro k hk
      change k ∉ S at hk
      simpa [cylinderPolynomial, hk, eval_readout, evaluateCode, R,
        retainedInterpolation, mul_comm, sub_eq_zero] using h (Sum.inr k)

/-- A single equality represents a finite disjunction of finite conjunctions
over an ordered field. Empty groups and empty lists retain their exact meanings. -/
theorem real_union_certificate {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) :
    (∏ a, ∑ b, (f a b)^2) = 0 ↔ ∃ a, ∀ b, f a b = 0 := by
  classical
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro a
  constructor
  · intro h b
    have hle : (f a b)^2 ≤ ∑ j, (f a j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f a j)) (Finset.mem_univ b)
    rw [h] at hle
    nlinarith
  · intro h
    simp [h]

theorem polynomial_union_certificate {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → MvPolynomial I ℝ) (z : I → ℝ) :
    MvPolynomial.eval z (∏ a, ∑ b, (f a b)^2) = 0 ↔
      ∃ a, ∀ b, MvPolynomial.eval z (f a b) = 0 := by
  simpa only [map_prod, map_sum, map_pow] using
    real_union_certificate (fun a b => MvPolynomial.eval z (f a b))

/-- Interpolation commutes with a field embedding, hence applies over k and R
    with identical coefficient formulas. -/
theorem interpolate_map (e : K →+* L) (J : Finset I) (t z : I → K) :
    (Lagrange.interpolate J t z).map e =
      Lagrange.interpolate J (e ∘ t) (e ∘ z) := by
  classical
  simp [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor,
    Function.comp_def, Polynomial.map_sum, Polynomial.map_prod]

theorem interpolateCoeffs_map {p : ℕ} (e : K →+* L) (J : Finset I)
    (t z : I → K) :
    interpolateCoeffs p J (e ∘ t) (e ∘ z) =
      e ∘ interpolateCoeffs p J t z := by
  funext j
  have h := congrArg (fun q : Polynomial L => q.coeff j.val) (interpolate_map e J t z)
  simpa [interpolateCoeffs, Function.comp_def, Polynomial.coeff_map] using h.symm

theorem evaluateCode_map {p : ℕ} (e : K →+* L) (t : I → K) (a : Fin p → K) :
    evaluateCode (e ∘ t) (e ∘ a) = e ∘ evaluateCode t a := by
  funext i
  simp [evaluateCode, Function.comp_def, map_sum, map_mul, map_pow]

/-- Rational trace for an arbitrary pair of algebraic predicates related by
    the field embedding. This now uses the concrete interpolation map. -/
theorem exact_field_trace {p : ℕ} (e : K →+* L) (t : I → K)
    (ht : Function.Injective t) (S J : Finset I) (hJ : J.card = p)
    (hret : ∀ i ∈ J, i ∉ S) (A : Set (Fin p → K)) (B : Set (Fin p → L))
    (htrace : ∀ a, e ∘ a ∈ B ↔ a ∈ A) (z : I → K) :
    e ∘ z ∈ EditCylinder (evaluateCode (e ∘ t)) B (S : Set I) ↔
      z ∈ EditCylinder (evaluateCode t) A (S : Set I) := by
  classical
  rw [cylinder_iff _ _ _ (retainedInterpolation (e ∘ t) (e.injective.comp ht) S J hJ hret),
      cylinder_iff _ _ _ (retainedInterpolation t ht S J hJ hret)]
  change (_ ∈ B ∧ _) ↔ (_ ∈ A ∧ _)
  simp only [retainedInterpolation, interpolateCoeffs_map, htrace, evaluateCode_map]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro i hi
    exact e.injective (g i hi)
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro i hi
    exact congrArg e (g i hi)

end Nightfall.Recoverability
