import GEUniformAffineMask
import GEOrderFourNineBitSupport

/-! The final affine-law and equality implications in §11.7.
Only the exact excluding-space cardinality bound is isolated as a premise. -/
namespace Nightfall.GEv6
open Finset

theorem shadow3_affine_entropy_bits_of_card_bound
    (hmax : ∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H → H.card ≤ 64)
    (D : Finset Mask16) (hD : XorSpace D) (a : Mask16)
    (hv : shadowVanish 3 (uniformAffineMask D a)) :
    10 ≤ entropy (uniformAffineMask D a) / Real.log 2 := by
  have hH := maskOrthogonal_space D
  have ha := (affine_mask_feasible_iff 3 D hD a).mp hv
  have hc : ((maskOrthogonal D).card : ℝ) ≤ 64 := by
    exact_mod_cast hmax (maskOrthogonal D) hH ha
  have hp : 0 < ((maskOrthogonal D).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (show (maskOrthogonal D).Nonempty from ⟨0,hH.1⟩))
  rw [affine_mask_entropy D hD a, annihilator_law_entropy _ hH]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  have hlog : Real.log (1024:ℝ) = 10 * Real.log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    norm_num
  rw [← hlog]
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ hp).mpr
  linarith

theorem shadow3_not_uniform_affine_of_card_bound
    (hmax : ∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H → H.card ≤ 64)
    (p : Mask16 → ℝ) (hv : shadowVanish 3 p)
    (hlt : entropy p / Real.log 2 < 10) :
    ¬ ∃ (D : Finset Mask16) (a : Mask16), XorSpace D ∧ p = uniformAffineMask D a := by
  rintro ⟨D,a,hD,rfl⟩
  exact (not_lt_of_ge (shadow3_affine_entropy_bits_of_card_bound hmax D hD a hv)) hlt

theorem manuscript_shadow3_nine_bit_exact (p : Mask16 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hv : shadowVanish 3 p) (h : entropy p / Real.log 2 = 9) :
    (∃ S : Finset Mask16, S.card = 512 ∧
      (∀ x, p x = if x ∈ S then 1/512 else 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ^^^ b ≠ 0 → maskCertificate 4 (a ^^^ b) = 0)) ∧
    (∀ s, s ≠ 0 → realMaskWalsh p s ≠ 0 →
      orbitIndex s ∈ ([6,9,15,19,21,29] : List ℕ)) :=
  ⟨manuscript_shadow3_nine_bit_support_difference p hp hp1 hv h,
   manuscript_shadow3_nine_bit_fourier_support p hp hp1 hv h⟩

end Nightfall.GEv6
