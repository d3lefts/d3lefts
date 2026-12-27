import AnnularBalancedDecode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual second-batch response in Paper III Theorem 4.1. At a smallest
positive first-batch magnitude, the squared reading is injective in all
remaining sign digits and the final coordinate, with the published λ.
The first-batch magnitudes and orientation of the anchor are explicit. -/
namespace Nightfall.AnnularAdaptiveConstruction
open Finset Nightfall.AnnularBalancedDecode

noncomputable def weight {n : ℕ} (j : Fin n) : ℝ := 3^j.val
noncomputable def weightSum (n : ℕ) : ℝ := ∑ j : Fin n, weight j
noncomputable def scale (n : ℕ) (R : ℝ) : ℝ := 1/(2*R*(weightSum n+1))
noncomputable def rowRatio (x y : ℝ) : ℝ := x^2 / max x y

/-- The actual unnormalized second-batch linear response from (4),
with the other coordinates represented as signed first-batch magnitudes. -/
noncomputable def response {n : ℕ} (R : ℝ) (m : Fin n → ℝ) (i : Fin n)
    (s : Fin n → ℤ) (t : ℝ) : ℝ :=
  m i + scale n R * (∑ j : Fin n,
    if j = i then 0 else rowRatio (m i) (m j) * weight j * (s j : ℝ) * m j) +
    scale n R * (m i)^2/(4*R)*t

/-- Exact code identity for a smallest positive anchor. The digit for
that anchor is omitted (zero); zero-magnitude coordinates have zero digit. -/
theorem response_eq_code {n : ℕ} (R : ℝ) (m : Fin n → ℝ) (i : Fin n)
    (s : Fin n → ℤ) (t : ℝ) (hR : 0 < R) (hi : 0 < m i)
    (hm : ∀ j, 0 ≤ m j) (hmin : ∀ j, 0 < m j → m i ≤ m j)
    (hs0 : ∀ j, m j = 0 → s j = 0) (hsi : s i = 0) :
    response R m i s t = m i + scale n R*(m i)^2*((code s : ℝ)+t/(4*R)) := by
  classical
  have he : (∑ j : Fin n, if j=i then 0 else
      rowRatio (m i) (m j) * weight j * (s j : ℝ) * m j) =
      (m i)^2 * (code s : ℝ) := by
    unfold code
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · subst j
      simp [hsi]
    · rw [if_neg hj]
      by_cases hz : m j=0
      · simp [hz, hs0 j hz]
      · have hp : 0 < m j := lt_of_le_of_ne (hm j) (Ne.symm hz)
        rw [rowRatio, max_eq_right (hmin j hp), weight]
        field_simp
  unfold response
  rw [he]
  ring

theorem abs_code_le {n : ℕ} (s : Fin n → ℤ)
    (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) : |(code s : ℝ)| ≤ weightSum n := by
  unfold code weightSum
  push_cast
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^j.val)]
  have hh : |(s j : ℝ)| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by exact_mod_cast (hs j).1, by exact_mod_cast (hs j).2⟩
  simpa [weight] using mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 3^j.val)

theorem scale_pos (n : ℕ) (R : ℝ) (hR : 0 < R) : 0 < scale n R := by
  unfold scale weightSum weight
  positivity

theorem positive_anchored_response {n : ℕ} (R : ℝ) (m : Fin n → ℝ) (i : Fin n)
    (s : Fin n → ℤ) (t : ℝ) (hR : 0 < R) (hi : 0 < m i) (hri : m i ≤ R)
    (hm : ∀ j, 0 ≤ m j) (hmin : ∀ j, 0 < m j → m i ≤ m j)
    (hs0 : ∀ j, m j = 0 → s j = 0) (hsi : s i = 0)
    (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (ht : -R ≤ t ∧ t ≤ R) :
    0 < response R m i s t := by
  rw [response_eq_code R m i s t hR hi hm hmin hs0 hsi]
  have hW : 0 ≤ weightSum n := by unfold weightSum weight; positivity
  have hcode := (abs_le.mp (abs_code_le s hs)).1
  have hden : 0 < 4*R := by positivity
  have ht' : -(1/4:ℝ) ≤ t/(4*R) := (le_div_iff₀ hden).2 (by linarith [ht.1])
  have hsc := scale_pos n R hR
  have hscden : 0 < 2*R*(weightSum n+1) := by positivity
  have hsmall : scale n R*m i*(weightSum n+1/4) ≤ 1/2 := by
    unfold scale
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hscden).2
    have hh := mul_le_mul_of_nonneg_right hri (show 0 ≤ weightSum n+1/4 by linarith)
    nlinarith [mul_nonneg hR.le (show 0 ≤ (3/4:ℝ) by norm_num)]
  have hlow := mul_le_mul_of_nonneg_left (show -(weightSum n+1/4) ≤ (code s : ℝ)+t/(4*R) by linarith) (show 0 ≤ scale n R*(m i)^2 by positivity)
  have hmul := mul_le_mul_of_nonneg_right hsmall hi.le
  nlinarith only [hlow, hmul, hi]

/-- Exact injectivity of the actual squared second-batch reading at a
positive minimum anchor, not merely injectivity of an abstract code. -/
theorem squared_response_injective {n : ℕ} (R : ℝ) (m : Fin n → ℝ) (i : Fin n)
    (s u : Fin n → ℤ) (t v : ℝ) (hR : 0 < R) (hi : 0 < m i) (hri : m i ≤ R)
    (hm : ∀ j, 0 ≤ m j) (hmin : ∀ j, 0 < m j → m i ≤ m j)
    (hs0 : ∀ j, m j = 0 → s j = 0) (hu0 : ∀ j, m j = 0 → u j = 0)
    (hsi : s i = 0) (hui : u i = 0)
    (hs : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (hu : ∀ j, -1 ≤ u j ∧ u j ≤ 1)
    (ht : -R ≤ t ∧ t ≤ R) (hv : -R ≤ v ∧ v ≤ R)
    (h : (response R m i s t)^2 = (response R m i u v)^2) : s=u ∧ t=v := by
  have ha := positive_anchored_response R m i s t hR hi hri hm hmin hs0 hsi hs ht
  have hb := positive_anchored_response R m i u v hR hi hri hm hmin hu0 hui hu hv
  have he : response R m i s t = response R m i u v := by
    exact le_antisymm ((sq_le_sq₀ ha.le hb.le).mp h.le) ((sq_le_sq₀ hb.le ha.le).mp h.ge)
  rw [response_eq_code R m i s t hR hi hm hmin hs0 hsi,
    response_eq_code R m i u v hR hi hm hmin hu0 hui] at he
  have hfac : scale n R*(m i)^2 ≠ 0 := ne_of_gt (by have := scale_pos n R hR; positivity)
  exact balanced_residual_injective s u hs hu R t v hR ht hv
    (mul_left_cancel₀ hfac (add_left_cancel he))

#print axioms response_eq_code
#print axioms positive_anchored_response
#print axioms squared_response_injective
end Nightfall.AnnularAdaptiveConstruction
