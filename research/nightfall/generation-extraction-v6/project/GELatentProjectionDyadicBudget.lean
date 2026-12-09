import GELatentProjectionActualStaged
import GELatentProjectionStageBudget

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section

def dyadicEnergy (d j : ℕ) : ℝ :=
  (d:ℝ)*stageRadius j/(stageRateE d*(stageRadius j/4)^((5:ℝ)/2))

def dyadicInformation (d : ℕ) (J0 : ℝ) (j : ℕ) : ℝ :=
  J0/(stageRateJ d*(stageRadius j/4)^((3:ℝ)))

theorem stage_radius_succ (j : ℕ) : stageRadius (j+1) = stageRadius j/2 := by
  unfold stageRadius
  rw [pow_succ,← div_div]

theorem dyadic_energy_succ (d j : ℕ) (hd : 0 < d) :
    dyadicEnergy d (j+1) = dyadicEnergy d j * (2:ℝ)^((3:ℝ)/2) := by
  unfold dyadicEnergy
  rw [stage_radius_succ]
  have h : stageRadius j / 2 / 4 = (stageRadius j / 4)/2 := by ring
  have hr := stage_radius_positive j
  rw [h, Real.div_rpow (by positivity : 0 ≤ stageRadius j/4) (by norm_num : 0 ≤ (2:ℝ))]
  have hpow : (2:ℝ)^((5:ℝ)/2) = 2*(2:ℝ)^((3:ℝ)/2) := by
    calc
      _ = (2:ℝ)^(1+(3:ℝ)/2) := by norm_num
      _ = _ := by rw [Real.rpow_add (by norm_num : 0 < (2:ℝ)),Real.rpow_one]
  rw [hpow]
  have hea := stage_energy_rate_positive hd
  have hq : 0 < (stageRadius j/4)^((5:ℝ)/2) := by positivity
  have ht : 0 < (2:ℝ)^((3:ℝ)/2) := by positivity
  field_simp
  <;> ring

theorem dyadic_information_succ (d j : ℕ) (hd : 0 < d) (J0 : ℝ) :
    dyadicInformation d J0 (j+1) = dyadicInformation d J0 j * 8 := by
  unfold dyadicInformation
  rw [stage_radius_succ]
  have h : stageRadius j / 2 / 4 = (stageRadius j / 4)/2 := by ring
  rw [h]
  have h3 (x : ℝ) : x^(3:ℝ) = x^(3:ℕ) := by norm_num [Real.rpow_natCast]
  simp only [h3,div_pow]
  have hr := stage_radius_positive j
  have hi := stage_information_rate_positive hd
  have hp : 0 < (stageRadius j)^3 := by positivity
  field_simp
  <;> ring

theorem dyadic_depth_budget (d N : ℕ) (hd : 0 < d) (J0 : ℝ) (hJ : 0 ≤ J0) :
    (stagedDepth d J0 (N+1):ℝ) ≤
      2*((N:ℝ)+1) + dyadicEnergy d N/(1-1/(2:ℝ)^((3:ℝ)/2)) +
        dyadicInformation d J0 N/(1-1/(8:ℝ)) := by
  let a : ℝ := (2:ℝ)^((3:ℝ)/2)
  have ha : 1 < a := by
    dsimp [a]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have he (j : ℕ) : dyadicEnergy d j = dyadicEnergy d 0*a^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [dyadic_energy_succ d j hd,ih,pow_succ]; ring
  have hi (j : ℕ) : dyadicInformation d J0 j = dyadicInformation d J0 0*(8:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [dyadic_information_succ d j hd J0,ih,pow_succ]; ring
  have hr0 := stage_radius_positive 0
  have hE0 : 0 ≤ dyadicEnergy d 0 := by
    unfold dyadicEnergy
    exact div_nonneg (mul_nonneg (by positivity) (stage_radius_positive 0).le)
      (mul_nonneg (stage_energy_rate_positive hd).le (Real.rpow_nonneg (by positivity) _))
  have hI0 : 0 ≤ dyadicInformation d J0 0 := by
    unfold dyadicInformation
    exact div_nonneg hJ
      (mul_nonneg (stage_information_rate_positive hd).le (Real.rpow_nonneg (by positivity) _))
  have hlen (j : ℕ) : stageLength d J0 j = ⌈max 1
      (max (dyadicEnergy d 0*a^j) (dyadicInformation d J0 0*(8:ℝ)^j))⌉₊ := by
    rw [← he,← hi]
    rfl
  unfold stagedDepth
  simp only [hlen]
  exact rounded_two_potential_schedule_budget a 8 (dyadicEnergy d 0) (dyadicInformation d J0 0)
    (dyadicEnergy d N) (dyadicInformation d J0 N) N ha (by norm_num) hE0 hI0
    (he N).ge (hi N).ge

end
end Nightfall.GEv6.LatentProjection
