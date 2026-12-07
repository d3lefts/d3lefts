import GEBentAdaptiveLower
import GEOneQueryEffect

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def walshTransition (t : AddChar V ℂ) (a : V) : ℂ :=
  ((sign t a / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)

theorem walsh_transition_isometry (z : V → ℂ) :
    (∑ t : AddChar V ℂ, ‖mapVec walshTransition z t‖^2) = ∑ a, ‖z a‖^2 := by
  let N : ℝ := Fintype.card V
  let D := Real.sqrt N
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : D^2 = N := Real.sq_sqrt hN.le
  have hD0 : D ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hnorm (u : ℂ) : ‖u‖^2 = u.re^2 + u.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre (t : AddChar V ℂ) :
      (mapVec walshTransition z t).re = polynomial univ (fun a => (z a).re) t / D := by
    unfold mapVec walshTransition polynomial
    rw [Complex.re_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change sign t a / D * (z a).re = (z a).re * sign t a / D
    ring
  have him (t : AddChar V ℂ) :
      (mapVec walshTransition z t).im = polynomial univ (fun a => (z a).im) t / D := by
    unfold mapVec walshTransition polynomial
    rw [Complex.im_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    change sign t a / D * (z a).im = (z a).im * sign t a / D
    ring
  simp_rw [hnorm, hre, him, div_pow, hD, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [uniform_parseval (fun a : V => binary_add_self_zero a),
      uniform_parseval (fun a : V => binary_add_self_zero a)]
  change (N * _ / N + N * _ / N) = _
  rw [mul_div_cancel_left₀ _ hN.ne', mul_div_cancel_left₀ _ hN.ne']

def acceptedWalshDiagonal (accepts : AddChar V ℂ → Bool) (t u : AddChar V ℂ) : ℂ :=
  if t=u ∧ accepts t = true then 1 else 0

theorem accepted_walsh_diagonal_qform (accepts : AddChar V ℂ → Bool)
    (z : AddChar V ℂ → ℂ) :
    (qform (acceptedWalshDiagonal accepts) z).re =
      ∑ t, if accepts t then ‖z t‖^2 else 0 := by
  unfold qform acceptedWalshDiagonal
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single t]
  · cases h : accepts t <;> simp [h,Complex.sq_norm,Complex.normSq_apply] <;> ring
  · intro u _ h
    simp [Ne.symm h]
  · simp

theorem accepted_walsh_diagonal_effect (accepts : AddChar V ℂ → Bool) :
    IsEffect (acceptedWalshDiagonal accepts) where
  herm := by
    intro t u
    by_cases h : t=u
    · subst u
      cases he : accepts t <;> simp [acceptedWalshDiagonal,he]
    · simp [acceptedWalshDiagonal,h,Ne.symm h]
  nonneg := by
    intro z
    rw [accepted_walsh_diagonal_qform]
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> positivity
  le_one := by
    intro z
    rw [accepted_walsh_diagonal_qform]
    apply Finset.sum_le_sum
    intro t _
    split_ifs <;> linarith [sq_nonneg ‖z t‖]

/-- The actual Boolean readout of the Fourier register is a legal effect on
the original query register, with no dimensional approximation. -/
theorem walsh_classification_effect (accepts : AddChar V ℂ → Bool) :
    IsEffect (compress walshTransition (acceptedWalshDiagonal accepts)) :=
  compress_isEffect (accepted_walsh_diagonal_effect accepts)
    (fun z => (walsh_transition_isometry z).le)

end
end Nightfall.GEv6.OneQuery
