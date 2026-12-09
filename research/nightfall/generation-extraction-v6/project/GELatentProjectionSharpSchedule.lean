import GELatentProjectionFixedTolerance

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section

theorem stage_rates_scale (d : ℕ) (hd : 0 < d) :
    stageRateE d = stageRateE 1/(d:ℝ)^6 ∧
    stageRateJ d = stageRateJ 1/(d:ℝ)^6 := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · unfold stageRateE
    push_cast
    have hp : 0 < Real.pi := Real.pi_pos
    rw [show 3/(32*12500*(Real.pi^2*(d:ℝ)^2)^6) =
      (3/(32*12500*(Real.pi^2*(1:ℝ)^2)^6))/(((d:ℝ)^6)^2) by field_simp <;> ring]
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity : 0 ≤ (d:ℝ)^6)]
  · unfold stageRateJ
    push_cast
    have hp : 0 < Real.pi := Real.pi_pos
    field_simp <;> ring

theorem dyadic_rounding_overhead (d N : ℕ) (hd : 0 < d) (τ : ℝ)
    (hτ : 0 < τ) (hτ4 : τ < stageRadius N) (hτ1 : τ ≤ 1) :
    2*((N:ℝ)+1) ≤ (d:ℝ)^7/τ^((3:ℝ)/2) := by
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn : (0:ℝ) ≤ n := by positivity
      linarith
  have hτN : τ * (2:ℝ)^N < 1/4 :=
    (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^N)).mp hτ4
  have hmul := mul_le_mul_of_nonneg_right (hpow N) hτ.le
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd7 : (1:ℝ) ≤ (d:ℝ)^7 := one_le_pow₀ hd1
  have hrpow : τ^((3:ℝ)/2) = τ*Real.sqrt τ := by
    calc
      _ = τ^(1+(1/2:ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hτ,Real.rpow_one,Real.sqrt_eq_rpow]
  have hs := Real.sqrt_le_sqrt hτ1
  rw [Real.sqrt_one] at hs
  have hsmall : τ^((3:ℝ)/2) ≤ τ := by
    rw [hrpow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hτ.le
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hτ _)).mpr
  have hh := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ 2*((N:ℝ)+1) by positivity)
  linarith

def scheduleEnergyConstant : ℝ :=
  1+(4:ℝ)^((5:ℝ)/2)/(stageRateE 1*(1-1/(2:ℝ)^((3:ℝ)/2)))

def scheduleInfoConstant : ℝ :=
  64/(stageRateJ 1*(1-1/(8:ℝ)))

theorem schedule_constants_positive :
    0 < scheduleEnergyConstant ∧ 0 < scheduleInfoConstant := by
  have he := stage_energy_rate_positive (d := 1) (by norm_num)
  have hi := stage_information_rate_positive (d := 1) (by norm_num)
  have ha : 1 < (2:ℝ)^((3:ℝ)/2) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hs : 0 < 1-1/(2:ℝ)^((3:ℝ)/2) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (show 0 < (2:ℝ)^((3:ℝ)/2) by positivity)).mpr
    simpa using ha
  unfold scheduleEnergyConstant scheduleInfoConstant
  exact ⟨by positivity,div_pos (by norm_num) (mul_pos hi (by norm_num))⟩

theorem fixed_decomposition_sharp_schedule {I A T : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype T] [DecidableEq T] [Nonempty T]
    (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
    (h1 : ∀ θ i,∑ a,P θ i a=1) (w : T → ℝ)
    (hw : ∀ θ,0 ≤ w θ) (hw1 : ∑ θ,w θ=1)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (hd : 0 < d) (hg : HasProdDegreeLE f d)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ (q : ℕ) (t : DTree I A), (∀ x,t.queries x ≤ q) ∧
      Ex P w (fun x => (f x-t.eval x)^2) ≤ τ ∧
      (q:ℝ) ≤ scheduleEnergyConstant*((d:ℝ)^7/τ^((3:ℝ)/2)) +
        scheduleInfoConstant*((d:ℝ)^6*mutInfo P w/τ^((3:ℝ))) := by
  obtain ⟨q,t,hq,hr,hcost⟩ := fixed_decomposition_tolerance P h0 h1 w hw hw1 f hb d hd hg τ hτ
  refine ⟨q,t,hq,hr,?_⟩
  have hJ : 0 ≤ mutInfo P w := by
    rw [← info_empty P w]
    exact info_nonneg P h0 h1 _ ∅ w rfl hw
  by_cases hτ4 : (1/4:ℝ) ≤ τ
  · simp only [hτ4,if_true] at hcost
    rw [hcost,Nat.cast_zero]
    exact add_nonneg
      (mul_nonneg schedule_constants_positive.1.le (by positivity))
      (mul_nonneg schedule_constants_positive.2.le (by positivity))
  · simp only [hτ4,if_false] at hcost
    obtain ⟨N,_,hN,hcost⟩ := hcost
    have hτ1 : τ ≤ 1 := by linarith [lt_of_not_ge hτ4]
    have hround := dyadic_rounding_overhead d N hd τ hτ hN hτ1
    have hscale := stage_rates_scale d hd
    have he0 := stage_energy_rate_positive (d := 1) (by norm_num)
    have hi0 := stage_information_rate_positive (d := 1) (by norm_num)
    have hdd : (0:ℝ)<d := by exact_mod_cast hd
    have hpow : 1 < (2:ℝ)^((3:ℝ)/2) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hden : 0 < 1-1/(2:ℝ)^((3:ℝ)/2) := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ (show 0 < (2:ℝ)^((3:ℝ)/2) by positivity)).mpr
      simpa using hpow
    have he : energyTolerance d τ/(1-1/(2:ℝ)^((3:ℝ)/2)) =
        (scheduleEnergyConstant-1)*((d:ℝ)^7/τ^((3:ℝ)/2)) := by
      unfold energyTolerance scheduleEnergyConstant
      rw [hscale.1]
      field_simp <;> ring
    have hi : informationTolerance d (mutInfo P w) τ/(1-1/(8:ℝ)) =
        scheduleInfoConstant*((d:ℝ)^6*mutInfo P w/τ^((3:ℝ))) := by
      unfold informationTolerance scheduleInfoConstant
      rw [hscale.2]
      field_simp <;> ring
    rw [he,hi] at hcost
    have hEq : (scheduleEnergyConstant-1)*((d:ℝ)^7/τ^((3:ℝ)/2)) =
      scheduleEnergyConstant*((d:ℝ)^7/τ^((3:ℝ)/2)) - (d:ℝ)^7/τ^((3:ℝ)/2) := by ring
    rw [hEq] at hcost
    linarith

end
end Nightfall.GEv6.LatentProjection
