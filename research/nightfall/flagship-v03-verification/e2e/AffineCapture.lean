import UniformCapture
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Powerset

open NumberField Module Real Finset
open scoped BigOperators
namespace Nightfall.Flagship

variable {K I J D : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq K]

/-- The finite mathematical root table. Its extraction via the earlier
    certified trace enumerator is a separate implementation obligation. -/
noncomputable def rootTable (K : Type) [Field K] [NumberField K] [DecidableEq K] : Finset K :=
  ((Polynomial.X : Polynomial K) ^ NumberField.Units.torsionOrder K -
    Polynomial.C 1).roots.toFinset

theorem mem_rootTable (w : K) :
    w ∈ rootTable K ↔ w ^ NumberField.Units.torsionOrder K = 1 := by
  classical
  unfold rootTable
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (Polynomial.X_pow_sub_C_ne_zero (NumberField.Units.torsionOrder_pos K) (1 : K))]
  simp [Polynomial.IsRoot, sub_eq_zero]

/-- Surviving monomials, allowing zero coordinates and zero exponent rows. -/
def activeTerms (v : I → K) : Finset I :=
  Finset.univ.filter (fun i => v i ≠ 0)

theorem activeTerms_power (v : I → K) (n : ℕ) (hn : 0 < n) :
    activeTerms (fun i => v i ^ n) = activeTerms v := by
  ext i
  by_cases h : v i = 0
  · simp [activeTerms, h, hn.ne']
  · simp [activeTerms, h, hn.ne']

theorem sum_activeTerms (a v : I → K) (n : ℕ) (hn : 0 < n) :
    (∑ i : I, a i * v i ^ n) =
      ∑ i : activeTerms v, a i * v i ^ n := by
  classical
  calc
    _ = ∑ i ∈ activeTerms v, a i * v i ^ n := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hz : v i = 0 := by simpa [activeTerms] using hi
      simp [hz, hn.ne']
    _ = _ := (Finset.sum_coe_sort (activeTerms v) (fun i : I => a i * v i ^ n)).symm

/-- Piecewise binomial locus with one finite list on each surviving
    monomial support. The index of the list depends only on the zeros
    of the argument, not its height. -/
def affineBinomialLocus (T : Finset K) (a : J → I → K) (v : I → K) : Prop :=
  binomialLocus (I := activeTerms v) T (fun j i => a j i) (fun i => v i)

/-- Extend the high-power theorem across all zero patterns. Bounds need
    only cover the finitely many coefficient restrictions. -/
theorem uniform_affine_capture (T : Finset K) (a : J → I → K)
    (hT : ∀ w : K, w ∈ T ↔ w ^ NumberField.Units.torsionOrder K = 1)
    (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ (S : Finset I), ∀ k ≤ S.card, ∀ j : J,
      τ (t + 5) ^ k * (1 + (log S.card + absLogHeight (fun i : S => a j i))) ≤ A)
    (v : I → K) (n : ℕ) (hn : 0 < n) (hlarge : 2 ^ τ (t + 14) * A ≤ n) :
    (∀ j, ∑ i : I, a j i * v i ^ n = 0) ↔
      affineBinomialLocus T a (fun i => v i ^ n) := by
  classical
  let S := activeTerms v
  have hS : activeTerms (fun i => v i ^ n) = S := activeTerms_power v n hn
  have hcard : Fintype.card S ≤ τ.dim t := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ S).trans card_le
  have hh (k : ℕ) (hk : k ≤ Fintype.card S) (j : J) :
      τ (t + 5) ^ k * (1 + (log (Fintype.card S) +
        absLogHeight (fun i : S => a j i))) ≤ A := by
    rw [Fintype.card_coe] at hk ⊢
    exact height_le S k hk j
  have hv (i : S) : v i ≠ 0 := (Finset.mem_filter.mp i.property).2
  unfold affineBinomialLocus
  rw [hS]
  simp only [sum_activeTerms _ v n hn]
  exact uniform_binomial_capture T (fun j (i : S) => a j i) _
    (NumberField.Units.torsionOrder_pos K) hT numberField_torsion_power
    τ t A degree_le discr_le hcard hh (fun i => v i) hv n hlarge

/-- The original affine monomial values commute with all powers,
    including when coordinates are zero. -/
def affineMonomial (α : I → D → ℕ) (x : D → K) (i : I) : K :=
  ∏ d : D, x d ^ α i d

theorem affineMonomial_power (α : I → D → ℕ) (x : D → K) (n : ℕ) (i : I) :
    affineMonomial α (fun d => x d ^ n) i = affineMonomial α x i ^ n := by
  classical
  unfold affineMonomial
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro d _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n]

/-- Arbitrary fixed polynomial systems, with no input support or root-table
    hypothesis. Threshold inequalities are explicit finite coefficient
    obligations; this theorem is not a formal executable SNF algorithm. -/
theorem uniform_affine_polynomial_capture (a : J → I → K)
    (α : I → D → ℕ) (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ (S : Finset I), ∀ k ≤ S.card, ∀ j : J,
      τ (t + 5) ^ k * (1 + (log S.card + absLogHeight (fun i : S => a j i))) ≤ A)
    (x : D → K) (n : ℕ) (hn : 0 < n) (hlarge : 2 ^ τ (t + 14) * A ≤ n) :
    (∀ j, ∑ i : I, a j i * affineMonomial α (fun d => x d ^ n) i = 0) ↔
      affineBinomialLocus (rootTable K) a (affineMonomial α (fun d => x d ^ n)) := by
  have he : affineMonomial α (fun d => x d ^ n) =
      (fun i => affineMonomial α x i ^ n) := funext (affineMonomial_power α x n)
  rw [he]
  exact uniform_affine_capture (rootTable K) a mem_rootTable τ t A degree_le
    discr_le card_le height_le (affineMonomial α x) n hn hlarge

/-- The coefficient-height obligations can be discharged uniformly
    over every support and every block count. This is an existence proof
    of a threshold; computable integer majorants from the presentation
    still need to be linked to the trace/height implementation. -/
theorem exists_uniform_affine_polynomial_threshold (a : J → I → K)
    (α : I → D → ℕ) (τ : GrowthScale) (t : ℕ)
    (degree_le : finrank ℚ K ≤ τ t)
    (card_le : Fintype.card I ≤ τ.dim t) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : D → K) (n : ℕ), N ≤ n →
      ((∀ j, ∑ i : I, a j i * affineMonomial α (fun d => x d ^ n) i = 0) ↔
        affineBinomialLocus (rootTable K) a (affineMonomial α (fun d => x d ^ n))) := by
  classical
  let L := Finset I × Fin (Fintype.card I + 1) × J
  let f : L → ℝ := fun p =>
    τ (t + 5) ^ (p.2.1 : ℕ) *
      (1 + (log p.1.card + absLogHeight (fun i : p.1 => a p.2.2 i)))
  let A : ℝ := abs (log (abs (discr K : ℝ))) + ∑ p : L, |f p|
  have hA : log |(discr K : ℝ)| ≤ A := by
    exact (le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun p _ => abs_nonneg (f p))))
  have hheight (S : Finset I) (k : ℕ) (hk : k ≤ S.card) (j : J) :
      τ (t + 5) ^ k * (1 + (log S.card + absLogHeight (fun i : S => a j i))) ≤ A := by
    let p : L := (S, ⟨k, Nat.lt_succ_of_le (hk.trans (Finset.card_le_univ S))⟩, j)
    change f p ≤ A
    have hs : |f p| ≤ ∑ p' : L, |f p'| :=
      Finset.single_le_sum (fun r _ => abs_nonneg (f r)) (Finset.mem_univ p)
    exact (le_abs_self _).trans (hs.trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ τ (t + 14) * A)
  refine ⟨M + 1, by omega, ?_⟩
  intro x n hn
  have hn_pos : 0 < n := by omega
  have hMn : M ≤ n := by omega
  have hlarge : 2 ^ τ (t + 14) * A ≤ (n : ℝ) :=
    hM.trans (by exact_mod_cast hMn)
  exact uniform_affine_polynomial_capture a α τ t A degree_le hA card_le hheight
    x n hn_pos hlarge

#print axioms exists_uniform_affine_polynomial_threshold
#print axioms mem_rootTable
#print axioms activeTerms_power
#print axioms sum_activeTerms
#print axioms uniform_affine_capture
#print axioms affineMonomial_power
#print axioms uniform_affine_polynomial_capture
end Nightfall.Flagship
