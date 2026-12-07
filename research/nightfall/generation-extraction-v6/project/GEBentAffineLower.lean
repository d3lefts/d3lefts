import GEMixCondMean

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The actual posterior mean retains precisely the Fourier coefficients in
the span of the paid parity labels. -/
theorem actual_affine_fourier_mean (L : Submodule (ZMod 2) V) (c : V → ℝ)
    (s0 : AddChar V ℂ) :
    postMean L (polynomial univ c) s0 =
      ∑ v ∈ (univ.filter fun v => v ∈ L), c v * sign s0 v := by
  unfold postMean polynomial
  simp_rw [sign_post, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc, Mix.sign_avg]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ L
  · rw [if_pos hv, if_pos ((Submodule.Quotient.mk_eq_zero L).mpr hv), mul_one]
  · rw [if_neg hv, if_neg (fun h => hv ((Submodule.Quotient.mk_eq_zero L).mp h)), mul_zero]

theorem actual_affine_fourier_bias (L : Submodule (ZMod 2) V) (c : V → ℝ) (B : ℝ)
    (hB : ∀ v, |c v| ≤ B) (s0 : AddChar V ℂ) :
    |postMean L (polynomial univ c) s0| ≤
      ((univ.filter fun v => v ∈ L).card : ℝ) * B := by
  rw [actual_affine_fourier_mean]
  calc
    _ ≤ ∑ v ∈ (univ.filter fun v => v ∈ L), |c v * sign s0 v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ (univ.filter fun v => v ∈ L), B := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul]
      have hh : |sign s0 v| = 1 := by
        rcases char_sign (fun y : V => binary_add_self_zero y) s0 v with h | h <;>
          simp [sign,h]
      rw [hh,mul_one]
      exact hB v
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem posterior_indicator_variance_formula (L : Submodule (ZMod 2) V)
    (f : AddChar V ℂ → ℝ) (hf : ∀ s, f s = 0 ∨ f s = 1) (s0 : AddChar V ℂ) :
    postVar L f s0 = postMean L f s0 * (1 - postMean L f s0) := by
  letI := quotFintype L
  let m := postMean L f s0
  let N := (Fintype.card (V ⧸ L) : ℝ)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hm : (∑ t : AddChar (V ⧸ L) ℂ, f (post L s0 t)) = N * m := by
    have hn := (div_mul_cancel₀ (∑ t : AddChar (V ⧸ L) ℂ, f (post L s0 t)) hN).symm
    exact hn.trans (mul_comm _ _)
  have hcount : (∑ _t : AddChar (V ⧸ L) ℂ, (1 : ℝ)) = N := card_addChar_quot L
  have hsq (t : AddChar (V ⧸ L) ℂ) :
      (f (post L s0 t) - m)^2 =
      (1 - 2*m) * f (post L s0 t) + 1 * m^2 := by
    rcases hf (post L s0 t) with h | h <;> rw [h] <;> ring
  change ((∑ t : AddChar (V ⧸ L) ℂ, (f (post L s0 t) - m)^2) / N) = m * (1-m)
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hm, hcount]
  field_simp
  <;> ring

theorem bent_indicator_affine_variance (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ)
    (hf : ∀ s, f s = 0 ∨ f s = 1) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * f s - 1)
    (B : ℝ) (hB : ∀ v, |c v| ≤ B)
    (hquarter : ((univ.filter fun v => v ∈ L).card : ℝ) * B ≤ 1/4)
    (s0 : AddChar V ℂ) :
    (15/64 : ℝ) ≤ postVar L f s0 := by
  have hb := (actual_affine_fourier_bias L c B hB s0).trans hquarter
  have hmean : postMean L (polynomial univ c) s0 = 2 * postMean L f s0 - 1 := by
    unfold postMean
    simp_rw [hfourier]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, card_addChar_quot L, sub_div, mul_div_assoc,
      div_self (by positivity)]
  rw [hmean] at hb
  rw [posterior_indicator_variance_formula L f hf s0]
  have hs : (2 * postMean L f s0 - 1)^2 ≤ (1/4 : ℝ)^2 := by
    rw [← sq_abs (2 * postMean L f s0 - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  nlinarith

end
end Nightfall.GEv6.OneQuery
