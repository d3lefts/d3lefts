/-
Targeted integration with the pinned v4.36.0 external library.
This file is a proof candidate, not a replay receipt.
-/
import FiniteClassification
import New.Corollaries.PowerSum.LowerBound
import New.WittVanishing.Range
import Lib.Height.Combination

open NumberField Module Real Finset
open scoped BigOperators
namespace Nightfall.Arithmetic

variable {K I B : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype B] [DecidableEq B]

/-- A torsion-entry grouping matrix has projective height zero. -/
theorem torsion_matrix_height_zero (M : Matrix B I K) (q : ℕ) (hq : 0 < q)
    (hM : ∀ j i, M j i = 0 ∨ M j i ^ q = 1) :
    absLogHeight (fun p : B × I => M p.1 p.2) = 0 := by
  have hpow : absLogHeight (fun p : B × I => M p.1 p.2 ^ q) = 0 := by
    apply absLogHeight_eq_zero_of_eq_zero_or_one
    intro p
    rcases hM p.1 p.2 with h | h
    · left
      simp [h, hq.ne']
    · exact Or.inr h
  rw [absLogHeight_pow] at hpow
  exact (mul_eq_zero.mp hpow).resolve_left (by exact_mod_cast hq.ne')

/-- The existing matrix-height estimate gives the exact logarithmic
overhead for grouping a bounded-height coefficient row. -/
theorem grouped_height_bound (c : I → B) (a η : I → K) (q n : ℕ)
    (hq : 0 < q) (hη : ∀ i, η i ^ q = 1) :
    absLogHeight (Nightfall.FiniteClassification.grouped Finset.univ c a η n) ≤
      log (Fintype.card I) + absLogHeight a := by
  classical
  let M : Matrix B I K := fun j i => if c i = j then η i ^ n else 0
  have hM : ∀ j i, M j i = 0 ∨ M j i ^ q = 1 := by
    intro j i
    by_cases h : c i = j
    · right
      change (if c i = j then η i ^ n else 0) ^ q = 1
      rw [if_pos h]
      calc
        (η i ^ n) ^ q = η i ^ (n * q) := (pow_mul _ _ _).symm
        _ = η i ^ (q * n) := by rw [Nat.mul_comm n q]
        _ = (η i ^ q) ^ n := pow_mul _ _ _
        _ = 1 := by rw [hη i, one_pow]
    · left
      simp [M, h]
  have hzero := torsion_matrix_height_zero M q hq hM
  have heq : M.mulVec a = Nightfall.FiniteClassification.grouped Finset.univ c a η n := by
    funext j
    simp [Matrix.mulVec, dotProduct, M, Nightfall.FiniteClassification.grouped,
      Finset.sum_filter, apply_ite, mul_comm]
  rw [← heq]
  simpa [hzero] using absLogHeight_mulVec_le M a

/-- The actual upstream noncancellation theorem, applied to grouped rows.
All input bases have already been represented by torsion blocks; zero terms
are removed before calling this lemma. -/
theorem grouped_non_cancellation (c : I → B) (a η : I → K) (β : B → K)
    (q n t : ℕ) (τ : GrowthScale) (A : ℝ)
    (hq : 0 < q) (hη : ∀ i, η i ^ q = 1)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (large : 2 ^ τ (t + 14) * A ≤ n)
    (card_le : Fintype.card B ≤ τ.dim t) (hb : ∀ j, β j ≠ 0)
    (nondegenerate : ∀ j k, IsOfFinOrder (β j / β k) → j = k)
    (height_le : τ (t + 5) ^ Fintype.card B *
      (1 + (log (Fintype.card I) + absLogHeight a)) ≤ A) :
    (∑ i : I, a i * (β (c i) * η i) ^ n) = 0 ↔
      ∀ j, Nightfall.FiniteClassification.grouped Finset.univ c a η n j = 0 := by
  classical
  apply Nightfall.FiniteClassification.zero_iff_grouped_zero
  intro h
  let γ := Nightfall.FiniteClassification.grouped Finset.univ c a η n
  have hγheight : τ (t + 5) ^ Fintype.card B * (1 + absLogHeight γ) ≤ A := by
    calc
      _ ≤ τ (t + 5) ^ Fintype.card B *
          (1 + (log (Fintype.card I) + absLogHeight a)) := by
        gcongr
        exact grouped_height_bound c a η q n hq hη
      _ ≤ A := height_le
  have hγ : γ = 0 := by
    by_contra hne
    have hnon := PowerSum.dotProduct_pow_ne_zero (a := γ) (b := β)
      (τ := τ) (t := t) (n := n) (A := A)
      degree_le discr_le large card_le hb nondegenerate hne hγheight
    apply hnon
    simpa [dotProduct, Pi.pow_apply, γ] using h
  intro j
  exact congrFun hγ j

#print axioms torsion_matrix_height_zero
#print axioms grouped_height_bound
#print axioms grouped_non_cancellation
end Nightfall.Arithmetic
