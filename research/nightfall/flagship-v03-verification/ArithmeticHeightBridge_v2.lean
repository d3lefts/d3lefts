/-
Targeted integration with the pinned v4.36.0 external library.
This file is a proof candidate, not a replay receipt.
-/
import FiniteClassification
import MathlibHeightCore
import New.Corollaries.PowerSum.LowerBound
import New.WittVanishing.Range
import Lib.Height.Combination

open NumberField Module Real Finset
open scoped BigOperators
namespace Nightfall.Arithmetic

variable {K I B : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype B] [DecidableEq B]

/-- Convert the independently checked relative height bound to the
absolute normalization used by the imported power-sum theorem. -/
theorem grouped_height_bound (c : I → B) (a η : I → K) (q n : ℕ)
    (hq : 0 < q) (hη : ∀ i, η i ^ q = 1) :
    absLogHeight (Nightfall.FiniteClassification.grouped Finset.univ c a η n) ≤
      log (Fintype.card I) + absLogHeight a := by
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  rw [absLogHeight_eq_logHeight_div_finrank, absLogHeight_eq_logHeight_div_finrank a]
  calc
    _ ≤ ((finrank ℚ K : ℝ) * log (Fintype.card I) + Height.logHeight a) /
        (finrank ℚ K : ℝ) :=
      div_le_div_of_nonneg_right (logHeight_grouped_le c a η q n hq hη) hd.le
    _ = _ := by
      rw [add_div, mul_comm (finrank ℚ K : ℝ), mul_div_cancel_right₀ _ hd.ne']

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

#print axioms grouped_height_bound
#print axioms grouped_non_cancellation
end Nightfall.Arithmetic
