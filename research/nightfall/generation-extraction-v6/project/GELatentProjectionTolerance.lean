import GELatentProjectionDyadicBudget
import GELatentProjectionStagedWyner

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section

theorem dyadic_tolerance_bracket (τ : ℝ) (hτ : 0 < τ) (hτ4 : τ < 1/4) :
    ∃ N, stageRadius (N+1) ≤ τ ∧ τ < stageRadius N := by
  classical
  have hpow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have hn : (0:ℝ) ≤ n := by positivity
      linarith
  obtain ⟨m,hm'⟩ := exists_nat_gt (1/(4*τ))
  have hm : 1/(4*τ) < (2:ℝ)^m :=
    hm'.trans_le ((le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (hpow m))
  have hex : ∃ n, stageRadius n ≤ τ := by
    refine ⟨m,?_⟩
    unfold stageRadius
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^m)).2
    have hh := (div_lt_iff₀ (show (0:ℝ)<4*τ by positivity)).1 hm
    linarith
  let n := Nat.find hex
  have hn : n ≠ 0 := by
    intro h
    have hn' := Nat.find_spec hex
    change stageRadius n ≤ τ at hn'
    rw [h] at hn'
    simp [stageRadius] at hn'
    linarith
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hq : N < Nat.find hex := by
    change N < n
    omega
  refine ⟨N,?_,lt_of_not_ge (Nat.find_min hex hq)⟩
  simpa only [← hN, Nat.succ_eq_add_one] using (Nat.find_spec hex)

def energyTolerance (d : ℕ) (τ : ℝ) : ℝ :=
  (d:ℝ)*(4:ℝ)^((5:ℝ)/2)/(stageRateE d*τ^((3:ℝ)/2))

def informationTolerance (d : ℕ) (J τ : ℝ) : ℝ :=
  64*J/(stageRateJ d*τ^((3:ℝ)))

theorem dyadic_energy_tolerance (d N : ℕ) (hd : 0 < d) (τ : ℝ)
    (hτ : 0 < τ) (hτN : τ ≤ stageRadius N) :
    dyadicEnergy d N ≤ energyTolerance d τ := by
  let r := stageRadius N
  have hr : 0 < r := stage_radius_positive N
  have he := stage_energy_rate_positive hd
  have hpow : r^((5:ℝ)/2) = r*r^((3:ℝ)/2) := by
    calc
      _ = r^(1+(3:ℝ)/2) := by norm_num
      _ = _ := by rw [Real.rpow_add hr,Real.rpow_one]
  have hrpow : 0 < r^((3:ℝ)/2) := Real.rpow_pos_of_pos hr _
  have hP : 0 < (4:ℝ)^((5:ℝ)/2) := by positivity
  calc
    dyadicEnergy d N = energyTolerance d r := by
      change (d:ℝ)*r/(stageRateE d*(r/4)^((5:ℝ)/2)) =
        (d:ℝ)*(4:ℝ)^((5:ℝ)/2)/(stageRateE d*r^((3:ℝ)/2))
      rw [Real.div_rpow hr.le (by norm_num : 0 ≤ (4:ℝ)),hpow]
      field_simp
      <;> ring
    _ ≤ energyTolerance d τ := by
      unfold energyTolerance
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos he (Real.rpow_pos_of_pos hτ _)) ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hτN (by norm_num)) he.le

theorem dyadic_info_tolerance (d N : ℕ) (hd : 0 < d) (J τ : ℝ)
    (hJ : 0 ≤ J) (hτ : 0 < τ) (hτN : τ ≤ stageRadius N) :
    dyadicInformation d J N ≤ informationTolerance d J τ := by
  let r := stageRadius N
  have hr : 0 < r := stage_radius_positive N
  have hi := stage_information_rate_positive hd
  calc
    dyadicInformation d J N = informationTolerance d J r := by
      change J/(stageRateJ d*(r/4)^((3:ℝ))) = 64*J/(stageRateJ d*r^((3:ℝ)))
      rw [Real.div_rpow hr.le (by norm_num : 0 ≤ (4:ℝ))]
      have hp : (4:ℝ)^((3:ℝ)) = 64 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        norm_num
      rw [hp]
      ring
    _ ≤ informationTolerance d J τ := by
      unfold informationTolerance
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos hi (Real.rpow_pos_of_pos hτ _)) ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hτN (by norm_num)) hi.le

theorem original_tree_tolerance {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (ν : (I → A) → ℝ) (hne : (wynerSet ν).Nonempty)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (hd : 0 < d) (hg : HasProdDegreeLE f d)
    (J : ℝ) (hJ : wynerCI ν < J) (hJ0 : 0 ≤ J) (τ : ℝ)
    (hτ : 0 < τ) (hτ4 : τ < 1/4) :
    ∃ (N q : ℕ) (t : DTree I A), stageRadius (N+1) ≤ τ ∧ τ < stageRadius N ∧
      (∀ x,t.queries x ≤ q) ∧
      (∑ x,ν x*(f x-t.eval x)^2) ≤ τ ∧
      (q:ℝ) ≤ 2*((N:ℝ)+1) +
        energyTolerance d τ/(1-1/(2:ℝ)^((3:ℝ)/2)) +
        informationTolerance d J τ/(1-1/(8:ℝ)) := by
  obtain ⟨N,hN,hN'⟩ := dyadic_tolerance_bracket τ hτ hτ4
  obtain ⟨t,hq,hr⟩ := actual_staged_tree_wyner ν hne f hb d hd hg J hJ (N+1)
  have ha : 1 < (2:ℝ)^((3:ℝ)/2) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hden : 0 ≤ 1-1/(2:ℝ)^((3:ℝ)/2) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (show 0 < (2:ℝ)^((3:ℝ)/2) by positivity)).mpr
    simpa using ha.le
  refine ⟨N,stagedDepth d J (N+1),t,hN,hN',hq,hr.trans hN,?_⟩
  refine (dyadic_depth_budget d N hd J hJ0).trans ?_
  exact add_le_add (add_le_add_right (div_le_div_of_nonneg_right
    (dyadic_energy_tolerance d N hd τ hτ hN'.le) hden) _)
    (div_le_div_of_nonneg_right (dyadic_info_tolerance d N hd J τ hJ0 hτ hN'.le) (by norm_num))

end
end Nightfall.GEv6.LatentProjection
