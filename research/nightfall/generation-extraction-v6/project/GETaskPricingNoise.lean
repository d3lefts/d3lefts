import GETaskPricingEvent

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section
variable {W : Type} [Fintype W] [DecidableEq W] [AddCommGroup W]

def taskNoise (S : Finset W) (a : ℝ) (x : W) : ℝ :=
  if x ∈ S then a / (S.card : ℝ) else (1-a) / ((univ \ S).card : ℝ)

theorem task_noise_nonnegative (S : Finset W) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ x, 0 ≤ taskNoise S a x := by
  intro x
  unfold taskNoise
  split
  · positivity
  · exact div_nonneg (sub_nonneg.mpr ha1) (Nat.cast_nonneg _)

theorem task_noise_success_mass (S : Finset W) (a : ℝ) (hS : S.Nonempty) :
    ∑ x ∈ S, taskNoise S a x = a := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  calc
    _ = ∑ _x ∈ S, a / (S.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [taskNoise,hx]
    _ = a := by simp [nsmul_eq_mul]; field_simp

theorem task_noise_failure_mass (S : Finset W) (a : ℝ)
    (hS : (univ \ S).Nonempty) :
    ∑ x ∈ univ \ S, taskNoise S a x = 1-a := by
  have hn : (((univ \ S).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  calc
    _ = ∑ _x ∈ univ \ S, (1-a) / (((univ \ S).card : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [taskNoise,(Finset.mem_sdiff.mp hx).2]
    _ = 1-a := by simp [nsmul_eq_mul]; field_simp

theorem task_noise_total (S : Finset W) (a : ℝ) (hS : S.Nonempty)
    (hc : (univ \ S).Nonempty) :
    ∑ x, taskNoise S a x = 1 := by
  have ht := Finset.sum_sdiff (f := taskNoise S a) (Finset.subset_univ S)
  rw [task_noise_failure_mass S a hc, task_noise_success_mass S a hS] at ht
  linarith

/-- Sample the center uniformly from a maximum affine slice's coset.
The additive noise is independent of that center. -/
def taskTranslationJoint (q : W → ℝ) (z : W × W) : ℝ :=
  q (z.1+z.2) / (Fintype.card W : ℝ)

theorem task_translation_left (q : W → ℝ) (hq : ∑ x, q x = 1) (x : W) :
    ∑ z, taskTranslationJoint q (x,z) = (Fintype.card W : ℝ)⁻¹ := by
  change ∑ z, q (x+z) / (Fintype.card W : ℝ) = _
  rw [← Finset.sum_div]
  have h : (∑ z, q (x + z)) = ∑ z, q z := by
    exact Equiv.sum_comp (Equiv.addLeft x) q
  rw [h, hq, one_div]

theorem task_translation_right (q : W → ℝ) (hq : ∑ x, q x = 1) (z : W) :
    ∑ x, taskTranslationJoint q (x,z) = (Fintype.card W : ℝ)⁻¹ := by
  simp only [taskTranslationJoint, add_comm _ z]
  exact task_translation_left q hq z

theorem task_translation_success (q : W → ℝ) (S : Finset W) :
    eventMass (fun z : W × W => decide (z.1 + z.2 ∈ S)) true
      (taskTranslationJoint q) = ∑ x ∈ S, q x := by
  have hN : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let r : W → ℝ := fun x => if x ∈ S then q x else 0
  unfold eventMass
  rw [Fintype.sum_prod_type]
  have he (x z : W) :
      eventPart (fun v : W × W => decide (v.1 + v.2 ∈ S)) true
        (taskTranslationJoint q) (x,z) =
      r (x+z) / (Fintype.card W : ℝ) := by
    by_cases h : x+z ∈ S <;> simp [h,r,eventPart,taskTranslationJoint]
  simp_rw [he, ← Finset.sum_div]
  have h (x : W) : (∑ z, r (x + z)) = ∑ z, r z :=
    Equiv.sum_comp (Equiv.addLeft x) r
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_assoc, mul_div_cancel₀ _ hN, ← Finset.sum_filter]
  simp [r]

end
end Nightfall.GEv6.TaskPricing
