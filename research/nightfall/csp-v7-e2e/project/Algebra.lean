import Statements

namespace Nightfall.CSP.V7

theorem homometry : Homometry := by
  unfold Homometry
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold visibility
    ring
  all_goals norm_num

theorem offset_cancellation : OffsetCancellation := by
  intro b q c r
  constructor <;> unfold qNumerator cNumerator evenArea <;> ring

theorem offset_noise : OffsetNoise := by
  intro a b c e he ha hb hc
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  constructor <;> rw [abs_le]
  · unfold qNumerator
    constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2,hc'.1,hc'.2]
  · unfold cNumerator
    constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2,hc'.1,hc'.2]

theorem null_cancellation : NullCancellation := by
  intro q r
  unfold nullArea
  ring

theorem null_noise : NullNoise := by
  intro r C e1 e2 d1 d2 hr hC he1 he2 h1 h2
  have hp : 0 < 2*r^4 := by positivity
  have h : |d2-4*d1| ≤ 36*C*r^5+e2+4*e1 := by
    rw [abs_le]
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    constructor <;> nlinarith only [h1'.1,h1'.2,h2'.1,h2'.2]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    |d2-4*d1| ≤ 36*C*r^5+e2+4*e1 := h
    _ = (18*C*r+(e2+4*e1)/(2*r^4))*(2*r^4) := by
      field_simp [ne_of_gt hr] <;> ring

-- Substituting the Lorentz curvature decomposition requires a separate
-- tensor lemma; the following is its exact contraction arithmetic.
theorem corner_angular : CornerAngular := by
  intro E S D S00 R
  ring

theorem fixed_volume_angular : FixedVolumeAngular := by
  intro L mean G
  ring

theorem gibbs_ratios : GibbsRatios := by
  intro c0 hc
  constructor <;> norm_num [spectralDenom] <;> field_simp [ne_of_gt hc] <;> ring

theorem resolution_minimum : ResolutionMinimum := by
  intro C B s t hC hs ht hB
  subst B
  have hs3 : 0 < s^3 := by positivity
  have ht3 : t^3 ≠ 0 := by positivity
  have ht4 : C*t^4/t^3 = C*t := by
    field_simp [ne_of_gt ht] <;> ring
  rw [ht4]
  have hfactor : 0 ≤ C*(s-t)^2*(3*s^2+2*s*t+t^2) := by positivity
  have hpoly : (3*C*s-(3*C*t+C*t))*s^3+C*t^4 =
      C*(s-t)^2*(3*s^2+2*s*t+t^2) := by ring
  have hh : 0 ≤ (3*C*s-(3*C*t+C*t))*s^3+C*t^4 := hpoly.symm ▸ hfactor
  have hdiv : 3*C*t+C*t-3*C*s ≤ C*t^4/s^3 := by
    rw [le_div_iff₀ hs3]
    linarith only [hh]
  linarith only [hdiv]

end Nightfall.CSP.V7
