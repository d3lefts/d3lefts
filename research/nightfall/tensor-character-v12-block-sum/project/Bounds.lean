import BaseModels

namespace Nightfall.TensorCharacterV12
open Finset
set_option maxHeartbeats 5000000
theorem exponent_closed (k r : ℕ) (hr : r < 3) :
    2 * depthExp (3*k+r) + k = 3*k*k + 2*r*k := by
  induction k with
  | zero =>
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  | succ k ih =>
    have hidx : 3*(k+1)+r = (3*k+r)+3 := by omega
    change 2*depthExp (3*(k+1)+r)+(k+1) = 3*(k+1)*(k+1)+2*r*(k+1)
    rw [hidx, depthExp]
    calc
      2 * (3*k+r+1+depthExp (3*k+r)) + (k+1) =
          (2*depthExp (3*k+r)+k) + (6*k+2*r+3) := by ring
      _ = _ := by rw [ih]; ring

theorem exponent_table :
    smallQueryExp 2 = 1 ∧ smallQueryExp 4 = 7 ∧
    generalQueryExp 6 = 20 ∧ generalQueryExp 8 = 32 := by decide

theorem norm_recurrence_step (L a c B W : ℝ) (p e : ℕ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hB0 : 0 ≤ B) (hB : B ≤ a * L^p) (hW : W ≤ c * L^e) :
    1+B+B*W ≤ (1+a+a*c)*L^(p+e) := by
  have hL0 : 0 ≤ L := by linarith
  have he : 1 ≤ L^e := one_le_pow₀ hL
  have hpe : 1 ≤ L^(p+e) := one_le_pow₀ hL
  have hpow : L^p ≤ L^(p+e) := by
    rw [pow_add]
    nlinarith [mul_nonneg (pow_nonneg hL0 p) (sub_nonneg.mpr he)]
  have h1 : B ≤ a*L^(p+e) := hB.trans (mul_le_mul_of_nonneg_left hpow ha)
  have h2 : B*W ≤ (a*c)*L^(p+e) := by
    calc
      _ ≤ B*(c*L^e) := mul_le_mul_of_nonneg_left hW hB0
      _ ≤ (a*L^p)*(c*L^e) := mul_le_mul_of_nonneg_right hB (mul_nonneg hc (pow_nonneg hL0 e))
      _ = _ := by rw [pow_add]; ring
  linarith only [hpe, h1, h2, show (1+a+a*c)*L^(p+e) = L^(p+e)+a*L^(p+e)+(a*c)*L^(p+e) by ring]

theorem stochastic_row_split {X : Type*} [Fintype X] [Nonempty X]
    (v : X → ℝ) (a : ℝ) (ha : 0 < a) (hz : ∑ x, v x = 0)
    (hn : ∑ x, |v x| ≤ a) :
    ∃ p n : X → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ n x) ∧
      (∑ x, p x = 1) ∧ (∑ x, n x = 1) ∧
      (∀ x, v x = (a/2)*(p x-n x)) := by
  classical
  let p₀ : X → ℝ := fun x => max (v x) 0
  let n₀ : X → ℝ := fun x => max (-v x) 0
  have hp : ∀ x, 0 ≤ p₀ x := fun x => le_max_right _ _
  have hneg : ∀ x, 0 ≤ n₀ x := fun x => le_max_right _ _
  have hdiff : ∀ x, p₀ x - n₀ x = v x := by
    intro x
    dsimp [p₀, n₀]
    by_cases hx : 0 ≤ v x
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have habs : ∀ x, p₀ x + n₀ x = |v x| := by
    intro x
    dsimp [p₀, n₀]
    by_cases hx : 0 ≤ v x
    · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx, add_zero]
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith), zero_add]
  have hm : (∑ x, p₀ x) = ∑ x, n₀ x := by
    have hs : (∑ x, (p₀ x - n₀ x)) = 0 := by simpa only [hdiff] using hz
    rw [Finset.sum_sub_distrib] at hs
    linarith
  have hmle : (∑ x, p₀ x) ≤ a/2 := by
    have hs : (∑ x, (p₀ x + n₀ x)) ≤ a := by simpa only [habs] using hn
    rw [Finset.sum_add_distrib, ← hm] at hs
    linarith
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  let m : ℝ := a/2 - ∑ x, p₀ x
  have hm0 : 0 ≤ m := sub_nonneg.mpr hmle
  let extra : X → ℝ := fun x => if x = x₀ then m else 0
  have hextra : ∀ x, 0 ≤ extra x := by
    intro x
    unfold extra
    split <;> positivity
  have hsum : ∑ x, extra x = m := by simp [extra]
  let p : X → ℝ := fun x => (p₀ x + extra x)/(a/2)
  let n : X → ℝ := fun x => (n₀ x + extra x)/(a/2)
  have ha2 : 0 < a/2 := by positivity
  refine ⟨p, n, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact div_nonneg (add_nonneg (hp x) (hextra x)) ha2.le
  · intro x; exact div_nonneg (add_nonneg (hneg x) (hextra x)) ha2.le
  · simp only [p, ← Finset.sum_div, Finset.sum_add_distrib, hsum]
    dsimp [m]
    apply (div_eq_iff (ne_of_gt ha2)).2
    ring
  · simp only [n, ← Finset.sum_div, Finset.sum_add_distrib, hsum]
    rw [← hm]
    dsimp [m]
    apply (div_eq_iff (ne_of_gt ha2)).2
    ring
  · intro x
    dsimp [p, n]
    have h : (a / 2) * ((p₀ x + extra x) / (a / 2) - (n₀ x + extra x) / (a / 2)) = p₀ x - n₀ x := by
      field_simp [ne_of_gt ha2] <;> ring
    rw [h, hdiff x]

end Nightfall.TensorCharacterV12
