import GETaskPricingAmbient
import GETaskPricingLower
import GETaskPricingCost

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6.SliceCircuit Nightfall.AllOrder.Quantum
noncomputable section
variable {W U A : Type} [Fintype W] [Fintype U] [Fintype A]
variable [DecidableEq W] [DecidableEq U] [DecidableEq A] [AddCommGroup W] [AddCommGroup U]

def taskPriceBits (P : W × (W × U) → ℝ) : ℝ :=
  Nightfall.GEv6.Extraction.klDiv P (taskIndependentLaw P) / Real.log 2

def FeasibleTaskLaw (label : A → W × U) (t : ℕ) (e : ℝ) (P : W × (W × U) → ℝ) : Prop :=
  (∀ v, 0 ≤ P v) ∧ (∑ v, P v = 1) ∧
  (∀ x, ∑ z, P (x,z) = (Fintype.card W : ℝ)⁻¹) ∧
  1 - e ≤ eventMass (fun v : W × (W × U) =>
    decide (v.1 ∈ coveredTargets label t v.2)) true P

theorem embedded_independent_law (u : U) (B : W × W → ℝ) :
    taskIndependentLaw (embedCenter u B) = embedCenter u (taskIndependentLaw B) := by
  funext v
  unfold taskIndependentLaw centerMarginal
  rw [embed_center_right]
  by_cases h : v.2.2 = u <;> simp [embedCenter,h]

theorem translated_independent_law (q : W → ℝ) (hq : ∑ x, q x = 1) :
    taskIndependentLaw (taskTranslationJoint q) =
      (fun _ => ((Fintype.card W : ℝ)⁻¹)^2) := by
  funext v
  unfold taskIndependentLaw centerMarginal
  rw [task_translation_right q hq]
  rw [div_eq_mul_inv, pow_two]

theorem task_slice_card_le_space (label : A → W × U) (t : ℕ) :
    maxSliceSize label t ≤ Fintype.card W := by
  obtain ⟨u,h⟩ := max_slice_attains label t
  rw [← h]
  exact Finset.card_le_univ _

theorem maximum_slice_clean_witness (label : A → W × U) (a0 : A)
    (h0 : label a0 = 0) (t : ℕ) (e : ℝ) (he : 0 ≤ e) :
    let p : ℝ := (maxSliceSize label t : ℝ) / Fintype.card W
    ∃ P, FeasibleTaskLaw label t e P ∧ taskPriceBits P = binaryKL (max p (1-e)) p / Real.log 2 := by
  dsimp only
  let n : ℝ := Fintype.card W
  let m := maxSliceSize label t
  let p : ℝ := (m : ℝ) / n
  let a := max p (1-e)
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card W : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W)
  have hm : 0 < m := max_slice_positive label a0 h0 t
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < p := div_pos hmR hn
  have hmN : m ≤ Fintype.card W := task_slice_card_le_space label t
  have hp1 : p ≤ 1 := (div_le_one hn).2 (by
    change (m : ℝ) ≤ (Fintype.card W : ℝ)
    exact_mod_cast hmN)
  have ha0 : 0 ≤ a := hp0.le.trans (le_max_left _ _)
  have ha1 : a ≤ 1 := max_le hp1 (by linarith)
  obtain ⟨u,hu⟩ := max_slice_attains label t
  let S := taskSlice (queryBall label t) u
  have hS : S.Nonempty := Finset.card_pos.mp (hu.symm ▸ hm)
  have hs : S.card = m := hu
  have finish (q : W → ℝ) (hq0 : ∀ w, 0 ≤ q w) (hq : ∑ w, q w = 1)
      (hqs : a ≤ ∑ w ∈ S, q w)
      (hqi : (∑ w, q w * (Real.log (q w) - Real.log n⁻¹)) = binaryKL a p) :
      ∃ P, FeasibleTaskLaw label t e P ∧ taskPriceBits P = binaryKL a p / Real.log 2 := by
    let B := taskTranslationJoint q
    let P := embedCenter u B
    have hleft (w : W) : ∑ z, P (w,z) = n⁻¹ :=
      (embed_center_left u B w).trans (task_translation_left q hq w)
    refine ⟨P,⟨?_,?_,hleft,?_⟩,?_⟩
    · exact fun v => embed_center_nonnegative u B
        (fun x => div_nonneg (hq0 _) hn.le) v
    · rw [Fintype.sum_prod_type]
      simp_rw [hleft]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    · change 1 - e ≤ eventMass _ true (embedCenter u B)
      rw [embed_center_success label t u B, task_translation_success q S]
      exact (le_max_right _ _).trans hqs
    · unfold taskPriceBits
      change Nightfall.GEv6.Extraction.klDiv (embedCenter u B)
        (taskIndependentLaw (embedCenter u B)) / Real.log 2 = _
      rw [embedded_independent_law,embed_center_kl,translated_independent_law q hq,
        translated_joint_kl_uniform q hq0,hqi]
  by_cases hone : p = 1
  · have hm' : m = Fintype.card W := by
      have h : (m : ℝ) = n := by linarith [(div_eq_iff hn.ne').mp hone]
      change (m : ℝ) = (Fintype.card W : ℝ) at h
      exact_mod_cast h
    have hfull : S = univ := Finset.eq_univ_of_card S (hs.trans hm')
    have hle : 1 - e ≤ p := by linarith [hone]
    have ha : a = 1 := (max_eq_left hle).trans hone
    let q : W → ℝ := fun _ => n⁻¹
    have hq : ∑ w, q w = 1 := by
      simp only [q,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    apply finish q (fun _ => inv_nonneg.mpr hn.le) hq
    · rw [hfull,ha,hq]
    · simp [q,ha,hone,binaryKL,bernoulliKLSplit]
  · have hc : (univ \ S).Nonempty := by
      apply Finset.card_pos.mp
      have h : (m : ℝ) < n := (div_lt_one hn).mp (lt_of_le_of_ne hp1 hone)
      change (m : ℝ) < (Fintype.card W : ℝ) at h
      have hm' : m < Fintype.card W := by exact_mod_cast h
      have hsum : (univ \ S).card + S.card = Fintype.card W := by
        simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      omega
    apply finish (taskNoise S a) (task_noise_nonnegative S a ha0 ha1)
      (task_noise_total S a hS hc)
    · rw [task_noise_success_mass S a hS]
    · simpa [p,n,hs] using task_noise_kl_exact S a ha0 ha1 hS hc

/-- The classical mutual-information cost has a minimum, attained by the
affine-slice channel; the center ranges over the whole ambient space. -/
theorem robust_task_price_exact (label : A → W × U) (a0 : A)
    (h0 : label a0 = 0) (t : ℕ) (e : ℝ) (he : 0 ≤ e) :
    let p : ℝ := (maxSliceSize label t : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, FeasibleTaskLaw label t e P ∧ taskPriceBits P = c}
      (binaryKL (max p (1-e)) p / Real.log 2) := by
  dsimp only
  constructor
  · exact maximum_slice_clean_witness label a0 h0 t e he
  · intro c hc
    obtain ⟨P,⟨hP,ht,_,ha⟩,rfl⟩ := hc
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact calibrated_task_generation_lower (coveredTargets label t)
      (maxSliceSize label t) (covered_targets_upper label t) (task_slice_card_le_space label t)
      (max_slice_positive label a0 h0 t) P hP ht (1-e) ha

theorem exact_task_price_zero_failure (label : A → W × U) (a0 : A)
    (h0 : label a0 = 0) (t : ℕ) :
    let p : ℝ := (maxSliceSize label t : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, FeasibleTaskLaw label t 0 P ∧ taskPriceBits P = c}
      (-Real.log p / Real.log 2) := by
  let p : ℝ := (maxSliceSize label t : ℝ) / Fintype.card W
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hp1 : p ≤ 1 := (div_le_one hn).2 (by exact_mod_cast task_slice_card_le_space label t)
  simpa [p,binaryKL,bernoulliKLSplit,max_eq_right hp1] using robust_task_price_exact label a0 h0 t 0 le_rfl

end
end Nightfall.GEv6.TaskPricing
