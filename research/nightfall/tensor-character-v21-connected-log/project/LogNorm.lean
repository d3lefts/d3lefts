import SymbolPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Nightfall.TensorCharacterV21
open Finset
open RealSeries
set_option maxHeartbeats 20000000

-- Weighted binomial expansion over subsets, including the zero-weight cases.
private theorem weighted_powerset {I : Type*} [DecidableEq I]
    (S : Finset I) (a b : ℝ) :
    (∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card)) =
      (a + b) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_powerset_insert hi]
    have h₁ :
        (∑ T ∈ S.powerset, a ^ T.card * b ^ ((insert i S).card - T.card)) =
        b * (∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hc := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [Finset.card_insert_of_notMem hi,
        show S.card + 1 - T.card = (S.card - T.card) + 1 by omega, pow_succ]
      ring
    have h₂ :
        (∑ T ∈ S.powerset, a ^ (insert i T).card *
          b ^ ((insert i S).card - (insert i T).card)) =
        a * (∑ T ∈ S.powerset, a ^ T.card * b ^ (S.card - T.card)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hiT,
        show S.card + 1 - (T.card + 1) = S.card - T.card by omega, pow_succ]
      ring
    rw [h₁, h₂, ih, Finset.card_insert_of_notMem hi, pow_succ]
    ring

-- Counting ordered disjoint choices with absolute weight at most 2^|T|.
private theorem orderedPower_abs_bound {I : Type*} [DecidableEq I]
    (a : Finset I → ℝ) (ha : ∀ T, |a T| ≤ (2 : ℝ)^T.card)
    (k : ℕ) (S : Finset I) :
    |orderedPower a k S| ≤ (2 * (k : ℝ)) ^ S.card := by
  induction k generalizing S with
  | zero =>
    by_cases hs : S = ∅
    · subst S
      simp [orderedPower]
    · have hc : S.card ≠ 0 := fun h => hs (Finset.card_eq_zero.mp h)
      simp [orderedPower, hs, zero_pow hc]
  | succ k ih =>
    simp only [orderedPower]
    calc
      _ ≤ ∑ T ∈ S.powerset, |a T * orderedPower a k (S \ T)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ S.powerset, (2:ℝ)^T.card *
          (2 * (k:ℝ))^(S.card - T.card) := by
        apply Finset.sum_le_sum
        intro T hT
        rw [abs_mul, ← Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
        exact mul_le_mul (ha T) (ih (S \ T)) (abs_nonneg _) (by positivity)
      _ = (2 + 2 * (k:ℝ))^S.card := weighted_powerset S _ _
      _ = _ := by push_cast; ring

theorem symbol_log_norm_bound {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (hx : ∀ i, |x i| = 1)
    (S : Finset I) (h : ℕ) (hs : S.card ≤ h) :
    |symbolLog p x S| ≤ (2 : ℝ)^h * (h : ℝ)^h := by
  classical
  by_cases hS : S = ∅
  · subst S
    have hp : Primitive p (∅ : Finset I) := by
      intro C hC hn
      exfalso
      exact hn.ne_empty (Finset.subset_empty.mp hC)
    rw [primitive_symbol_log_zero p x ∅ hp, abs_zero]
    positivity
  have hu : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hh : 0 < h := by omega
  let w := symbolMobius p x
  let F := wSeries w S
  let a : Finset I → ℝ := fun T => if T = ∅ then 0 else w T
  have ha : ∀ T, |a T| ≤ (2:ℝ)^T.card := by
    intro T
    by_cases ht : T = ∅
    · simp [a, ht]
    · simpa [a, ht, w] using symbol_mobius_norm p x hx T
  have hcoeff : ∀ T ⊆ S, squareCoeff (F-1) T = a T := by
    intro T hT
    unfold squareCoeff
    rw [map_sub, MvPolynomial.coeff_sub]
    change squareCoeff F T - squareCoeff 1 T = a T
    rw [wSeries_squareCoeff w S T hT, sq_one]
    by_cases ht : T = ∅
    · subst T
      simp [a, w, symbol_mobius_empty]
    · simp [a, ht]
  have hsum : symbolLog p x S =
      ∑ k ∈ range (S.card+1), logScalar k * orderedPower a k S := by
    unfold symbolLog
    change squareCoeff (PowerSeries.logOf F) S = _
    rw [log_square_formula F (RealLog.constant_wSeries w S (symbol_mobius_empty p x))
      (wSeries_homogeneous w S)]
    apply Finset.sum_congr rfl
    intro k _
    rw [orderedPower_congr _ a S hcoeff k]
  rw [hsum, Finset.sum_range_succ']
  have hzero : logScalar 0 = 0 := by simp [logScalar]
  rw [hzero, zero_mul, add_zero]
  -- For a positive k, the 1/k in log cancels one factor k.
  have hterm (k : ℕ) (hk : k ∈ range S.card) :
      |logScalar (k+1) * orderedPower a (k+1) S| ≤
        (2:ℝ)^h * (h:ℝ)^(h-1) := by
    have hkn : k+1 ≤ S.card := by
      have := Finset.mem_range.mp hk
      omega
    have hkpos : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    have hkh : ((k+1:ℕ):ℝ) ≤ (h:ℝ) := by exact_mod_cast (hkn.trans hs)
    have hhone : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have habs : |logScalar (k+1)| = 1 / ((k+1:ℕ):ℝ) := by
      simp [logScalar, abs_div, abs_pow, abs_of_pos hkpos]
    have hcancel : (1 / ((k+1:ℕ):ℝ)) *
        (2 * ((k+1:ℕ):ℝ))^S.card =
        (2:ℝ)^S.card * ((k+1:ℕ):ℝ)^(S.card-1) := by
      rw [mul_pow]
      have he : S.card - 1 + 1 = S.card := by omega
      have hpow : ((k+1:ℕ):ℝ)^S.card =
          ((k+1:ℕ):ℝ)^(S.card-1) * ((k+1:ℕ):ℝ) := by rw [← pow_succ, he]
      rw [hpow]
      calc
        _ = (1 / ((k+1:ℕ):ℝ)) *
            ((2:ℝ)^S.card * (((k+1:ℕ):ℝ)^(S.card-1) * ((k+1:ℕ):ℝ))) := rfl
        _ = _ := by field_simp
    calc
      _ = |logScalar (k+1)| * |orderedPower a (k+1) S| := abs_mul _ _
      _ ≤ (1 / ((k+1:ℕ):ℝ)) * (2 * ((k+1:ℕ):ℝ))^S.card := by
        rw [habs]
        exact mul_le_mul_of_nonneg_left (orderedPower_abs_bound a ha (k+1) S) (by positivity)
      _ = (2:ℝ)^S.card * ((k+1:ℕ):ℝ)^(S.card-1) := hcancel
      _ ≤ (2:ℝ)^h * (h:ℝ)^(h-1) := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (by norm_num) hs
        · exact (pow_le_pow_left₀ (le_of_lt hkpos) hkh _).trans
            (pow_le_pow_right₀ hhone (by omega))
        · positivity
        · positivity
  calc
    _ ≤ ∑ k ∈ range S.card, |logScalar (k+1) * orderedPower a (k+1) S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range S.card, (2:ℝ)^h * (h:ℝ)^(h-1) :=
      Finset.sum_le_sum hterm
    _ = (S.card:ℝ) * ((2:ℝ)^h * (h:ℝ)^(h-1)) := by simp
    _ ≤ (h:ℝ) * ((2:ℝ)^h * (h:ℝ)^(h-1)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by
      have he : h - 1 + 1 = h := by omega
      calc
        _ = (2:ℝ)^h * ((h:ℝ)^(h-1) * (h:ℝ)) := by ring
        _ = _ := by rw [← pow_succ, he]

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.symbol_log_norm_bound
