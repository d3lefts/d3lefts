import GEMixTheorem

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery
open Classical
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- Pinching in the actual query-class partition followed by transcript sign conjugation. -/
def pinchPhase (cls : ι → K) (κ : ι → ℝ) (M : ι → ι → ℂ) (a b : ι) : ℂ :=
  if cls a = cls b then (κ a : ℂ) * M a b * (κ b : ℂ) else 0

private theorem pinching_star_real (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal _

def phaseComponent (cls : ι → K) (κ : ι → ℝ) (z : ι → ℂ) (c : K) (a : ι) : ℂ :=
  if cls a = c then (κ a : ℂ) * z a else 0

theorem pinched_phase_qform (cls : ι → K) (κ : ι → ℝ) (M : ι → ι → ℂ) (z : ι → ℂ) :
    qform (pinchPhase cls κ M) z = ∑ c, qform M (phaseComponent cls κ z c) := by
  unfold qform
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single (cls a)]
  · by_cases hab : cls a = cls b
    · simp only [phaseComponent, pinchPhase, if_pos rfl, if_pos hab, if_pos hab.symm,
        if_true, star_mul', pinching_star_real] <;> ring
    · simp [phaseComponent, pinchPhase, hab, Ne.symm hab]
  · intro c _ hca
    simp [phaseComponent, Ne.symm hca]
  · simp

theorem pinched_phase_is_effect (cls : ι → K) (κ : ι → ℝ)
    (hκ : ∀ a, κ a * κ a = 1) (M : ι → ι → ℂ) (hM : IsEffect M) :
    IsEffect (pinchPhase cls κ M) where
  herm := by
    intro a b
    by_cases h : cls a = cls b
    · simp only [pinchPhase, if_pos h, if_pos h.symm, hM.herm a b, if_true, star_mul', pinching_star_real] <;> ring
    · simp [pinchPhase, h, Ne.symm h]
  nonneg := by
    intro z
    rw [pinched_phase_qform, Complex.re_sum]
    exact Finset.sum_nonneg (fun c _ => hM.nonneg _)
  le_one := by
    intro z
    rw [pinched_phase_qform, Complex.re_sum]
    calc
      _ ≤ ∑ c : K, ∑ a, ‖phaseComponent cls κ z c a‖ ^ 2 :=
        Finset.sum_le_sum (fun c _ => hM.le_one _)
      _ = ∑ a, ‖z a‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_eq_single (cls a)]
        · rw [phaseComponent, if_pos rfl, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, sq, hκ, one_mul]
        · intro c _ hc
          simp [phaseComponent, Ne.symm hc]
        · simp

theorem pinched_stage_two_acceptance (cls : ι → K) (κ : ι → ℝ)
    (M : ι → ι → ℂ) (pw z : ι → ℝ) :
    accept (gram pw (pinchPhase cls κ M)) z =
      blockG cls (gram pw M) (fun a => z a * κ a) := by
  unfold accept blockG
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases h : cls a = cls b
  · simp only [gram, pinchPhase, if_pos h, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [gram,pinchPhase,h]

end
end Nightfall.GEv6.Mix
