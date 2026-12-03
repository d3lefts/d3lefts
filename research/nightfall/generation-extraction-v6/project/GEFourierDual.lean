import GEWalshCollision

/-! Fourier atom and autocorrelation/entropy certificates (§11.4).
All estimates apply to arbitrary normalized nonnegative laws. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A band-limited majorant of the origin bounds any atom, by translating
the majorant before taking expectation under the feasible law. -/
theorem walsh_translated_majorant_atom (h₂ : ∀ x : G, x+x=0)
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (B : Finset (AddChar G ℂ)) (z : AddChar G ℂ) (hz : z ∈ B)
    (hztriv : ∀ x, sign z x = 1)
    (hvanish : ∀ s ∈ B, s ≠ z → walshReal p s = 0)
    (c : AddChar G ℂ → ℝ)
    (hP : ∀ x : G, (if x = 0 then (1:ℝ) else 0) ≤ ∑ s ∈ B, c s * sign s x) :
    ∀ a, p a ≤ c z := by
  classical
  intro a
  let P (x : G) : ℝ := ∑ s ∈ B, c s * sign s x
  have hE :
      (∑ x, p x * P (a + x)) = ∑ s ∈ B, (c s * sign s a) * walshReal p s := by
    calc
      _ = ∑ x, ∑ s ∈ B, (c s * sign s a) * (p x * sign s x) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold P
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [← sign_mul h₂]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [walshReal, Finset.mul_sum]
  have hmean : (∑ x, p x * P (a + x)) = c z := by
    rw [hE, Finset.sum_eq_single z]
    · simp only [walsh_at_trivial p z hztriv, h1, hztriv, mul_one]
    · intro s hs hne
      rw [hvanish s hs hne, mul_zero]
    · intro hn
      exact (hn hz).elim
  have hpos (x : G) : 0 ≤ P x := by
    have hn : (0 : ℝ) ≤ (if x = 0 then 1 else 0) := by split <;> norm_num
    exact hn.trans (hP x)
  have horigin : 1 ≤ P 0 := by simpa using hP 0
  calc
    p a = p a * 1 := by ring
    _ ≤ p a * P (a + a) := by
      rw [h₂]
      exact mul_le_mul_of_nonneg_left horigin (hp a)
    _ ≤ ∑ x, p x * P (a + x) :=
      Finset.single_le_sum (fun x _ => mul_nonneg (hp x) (hpos (a + x))) (mem_univ a)
    _ = c z := hmean

/-- The collision certificate and its Shannon consequence in one
endpoint, with the unnormalized Walsh convention. -/
theorem walsh_autocorrelation_entropy_certificate (h₂ : ∀ x : G, x+x=0)
    (F p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (B : Finset (AddChar G ℂ)) (z : AddChar G ℂ) (hz : z ∈ B)
    (hztriv : ∀ x, sign z x = 1)
    (hvanish : ∀ s ∈ B, s ≠ z → walshReal p s = 0)
    (hcert : ∀ s, s ∉ B → walshReal F s ≤ 0) :
    (∑ x, (p x)^2) ≤ walshReal F z / ((Fintype.card G : ℝ) * F 0) ∧
      Real.log (((Fintype.card G : ℝ) * F 0) / walshReal F z) ≤ entropy p := by
  have hcap := walsh_collision_certificate h₂ F p hp h1 hF hF0 B z hz hztriv hvanish hcert
  refine ⟨hcap, ?_⟩
  have hpos : 0 < ∑ x, (p x)^2 := by
    have ha : ∃ x, 0 < p x := by
      by_contra! h
      have hs := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset G)) => h x)
      rw [h1] at hs
      norm_num at hs
    obtain ⟨a, ha⟩ := ha
    exact (sq_pos_of_pos ha).trans_le
      (Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset G)) => sq_nonneg (p x)) (mem_univ a))
  have hFpos : 0 < walshReal F z := by
    rw [walsh_at_trivial F z hztriv]
    exact hF0.trans_le
      (Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset G)) => hF x) (mem_univ 0))
  have hden : 0 < (Fintype.card G : ℝ) * F 0 := by positivity
  have hl := Real.log_le_log hpos hcap
  rw [Real.log_div hFpos.ne' hden.ne'] at hl
  rw [Real.log_div hden.ne' hFpos.ne']
  linarith only [hl, entropy_ge_collision p hp h1]

end Nightfall.GEv6
