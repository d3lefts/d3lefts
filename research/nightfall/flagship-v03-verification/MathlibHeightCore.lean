import FiniteClassification
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.Height.NumberField

open scoped BigOperators
open Height
namespace Nightfall.Arithmetic

variable {K I B : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype B] [DecidableEq B]

/-- Direct Mathlib height-zero lemma, independent of external arithmetic proofs. -/
theorem logHeight_zero_of_zero_or_one {J : Type} [Finite J] (x : J → K)
    (h : ∀ j, x j = 0 ∨ x j = 1) : logHeight x = 0 := by
  classical
  let y : Unit ⊕ Unit → K := Sum.elim (1 : Unit → K) (0 : Unit → K)
  let f : J → Unit ⊕ Unit := fun j => if x j = 0 then .inr () else .inl ()
  have hxy : x = y ∘ f := by
    funext j
    rcases h j with hj | hj <;> simp [y, f, hj, Function.comp_def]
  have hy : logHeight y = 0 := by
    simp [y, logHeight_sumElim_zero_eq]
  apply le_antisymm _ (logHeight_nonneg x)
  rw [hxy, ← hy]
  exact logHeight_comp_le f y

/-- If every entry of a matrix is zero or a qth root of unity,
its relative projective logarithmic height is zero. -/
theorem logHeight_torsion_entries_zero (M : B × I → K) (q : ℕ)
    (hq : 0 < q) (hM : ∀ p, M p = 0 ∨ M p ^ q = 1) :
    logHeight M = 0 := by
  have hpow : logHeight (M ^ q) = 0 := by
    apply logHeight_zero_of_zero_or_one
    intro p
    rcases hM p with h | h
    · left
      simp [Pi.pow_apply, h, hq.ne']
    · exact Or.inr h
  rw [logHeight_pow] at hpow
  exact (mul_eq_zero.mp hpow).resolve_left (by exact_mod_cast hq.ne')

/-- The height overhead of a torsion grouping is at most degree times log arity,
in Mathlib's relative normalization. -/
theorem logHeight_grouped_le (c : I → B) (a η : I → K) (q n : ℕ)
    (hq : 0 < q) (hη : ∀ i, η i ^ q = 1) :
    logHeight (Nightfall.FiniteClassification.grouped Finset.univ c a η n) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (Fintype.card I) + logHeight a := by
  classical
  let M : B × I → K := fun p => if c p.2 = p.1 then η p.2 ^ n else 0
  have hM : ∀ p, M p = 0 ∨ M p ^ q = 1 := by
    intro p
    by_cases h : c p.2 = p.1
    · right
      change (if c p.2 = p.1 then η p.2 ^ n else 0) ^ q = 1
      rw [if_pos h, ← pow_mul, Nat.mul_comm n q, pow_mul, hη, one_pow]
    · left
      simp [M, h]
  have hzero := logHeight_torsion_entries_zero M q hq hM
  have heq : (fun j => ∑ i, M (j,i) * a i) =
      Nightfall.FiniteClassification.grouped Finset.univ c a η n := by
    funext j
    unfold Nightfall.FiniteClassification.grouped
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : c i = j <;> simp [M, h, mul_comm]
  rw [← heq]
  simpa [hzero, NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] using
    logHeight_linearMap_apply_le M a

#print axioms logHeight_zero_of_zero_or_one
#print axioms logHeight_torsion_entries_zero
#print axioms logHeight_grouped_le

end Nightfall.Arithmetic
