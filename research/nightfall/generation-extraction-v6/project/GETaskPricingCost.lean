import GETaskPricingNoise

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section
variable {W : Type} [Fintype W] [DecidableEq W] [AddCommGroup W]

theorem translated_joint_kl_uniform (r : W → ℝ) (hr : ∀ x, 0 ≤ r x) :
    Nightfall.GEv6.Extraction.klDiv (taskTranslationJoint r)
      (fun _ => ((Fintype.card W : ℝ)⁻¹)^2) =
    ∑ x, r x * (Real.log (r x) - Real.log ((Fintype.card W : ℝ)⁻¹)) := by
  let n : ℝ := Fintype.card W
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card W : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
  let c : W → ℝ := fun x => r x * (Real.log (r x) - Real.log n⁻¹)
  have he (x z : W) :
      taskTranslationJoint r (x,z) *
        (Real.log (taskTranslationJoint r (x,z)) - Real.log (n⁻¹ ^ 2)) = c (x+z) / n := by
    change (r (x+z) / n) * (Real.log (r (x+z) / n) - Real.log (n⁻¹ ^ 2)) =
      c (x+z) / n
    rcases (hr (x+z)).eq_or_lt with h | h
    · simp [c, ← h]
    · rw [Real.log_div h.ne' hn.ne', Real.log_pow, Real.log_inv]
      unfold c
      rw [Real.log_inv]
      ring
  unfold Nightfall.GEv6.Extraction.klDiv
  change (∑ z : W × W, taskTranslationJoint r z *
    (Real.log (taskTranslationJoint r z) - Real.log (n⁻¹ ^ 2))) = ∑ x, c x
  rw [Fintype.sum_prod_type]
  simp_rw [he, ← Finset.sum_div]
  have hh (x : W) : (∑ z, c (x + z)) = ∑ z, c z :=
    Equiv.sum_comp (Equiv.addLeft x) c
  simp_rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * (∑ x, c x) / n = _
  rw [mul_div_assoc]
  exact mul_div_cancel₀ _ hn.ne'

theorem constant_task_kl_block (n k a : ℝ) (hn : 0 < n) (hk : 0 < k) (ha : 0 ≤ a) :
    k * ((a/k) * (Real.log (a/k) - Real.log n⁻¹)) =
      a * (Real.log a - Real.log (k/n)) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.log_div h.ne' hk.ne', Real.log_div hk.ne' hn.ne', Real.log_inv]
    field_simp
    <;> ring

theorem task_noise_kl_exact (S : Finset W) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hS : S.Nonempty) (hC : (univ \ S).Nonempty) :
    let p := (S.card : ℝ)/(Fintype.card W : ℝ)
    (∑ x, taskNoise S a x *
      (Real.log (taskNoise S a x) - Real.log ((Fintype.card W : ℝ)⁻¹))) =
      binaryKL a p := by
  dsimp only
  let n : ℝ := Fintype.card W
  let k : ℝ := S.card
  let l : ℝ := (univ \ S).card
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card W : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
  have hk : 0 < k := by
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hl : 0 < l := by
    dsimp only [l]
    exact_mod_cast Finset.card_pos.mpr hC
  let R := fun x => taskNoise S a x * (Real.log (taskNoise S a x) - Real.log n⁻¹)
  have h := Finset.sum_sdiff (f:=R) (Finset.subset_univ S)
  have he : (∑ x ∈ S, R x) = k * ((a/k)*(Real.log (a/k)-Real.log n⁻¹)) := by
    calc
      _ = ∑ _x ∈ S, ((a/k)*(Real.log (a/k)-Real.log n⁻¹)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [R,taskNoise,hx,k]
      _ = _ := by simp [k,nsmul_eq_mul]
  have hf : (∑ x ∈ univ \ S, R x) =
      l * (((1-a)/l)*(Real.log ((1-a)/l)-Real.log n⁻¹)) := by
    calc
      _ = ∑ _x ∈ univ \ S, (((1-a)/l)*(Real.log ((1-a)/l)-Real.log n⁻¹)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [R,taskNoise,(Finset.mem_sdiff.mp hx).2,l]
      _ = _ := by simp [l,nsmul_eq_mul]
  change (∑ x, R x) = binaryKL a (k/n)
  rw [← h, he, hf, constant_task_kl_block n k a hn hk ha,
    constant_task_kl_block n l (1-a) hn hl (sub_nonneg.mpr ha1)]
  have hcard : l + k = n := by
    dsimp only [l,k,n]
    have hz := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    exact_mod_cast (show (univ \ S).card + S.card = Fintype.card W by simpa using hz)
  have hl' : l/n = 1-k/n := by field_simp; linarith
  rw [hl']
  unfold binaryKL bernoulliKLSplit
  ring

end
end Nightfall.GEv6.TaskPricing
