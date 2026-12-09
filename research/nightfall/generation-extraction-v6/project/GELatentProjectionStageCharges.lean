import GELatentProjectionStageTree

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]
variable (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
  (h1 : ∀ θ i,∑ a,P θ i a=1) {d : ℕ}

def stageRisk (s : BayesStage I A T d) : ℝ :=
  mvar P s.weight s.target / Vs s.weight

def stageE (s : BayesStage I A T d) : ℝ := posteriorEnergy P s.weight s.target
def stageJ (s : BayesStage I A T d) : ℝ := Info P s.paid s.weight

def stageRateE (d : ℕ) : ℝ :=
  Real.sqrt (3 / (32 * 12500 * (Real.pi^2*(d:ℝ)^2)^6))
def stageRateJ (d : ℕ) : ℝ :=
  1 / (93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2)

theorem sqrt_stage_rate (v : ℝ) (hv : 0 ≤ v) (d : ℕ) (hd : 0 < d) :
    Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) =
      stageRateE d * v ^ ((5:ℝ)/2) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let c : ℝ := 3 / (32 * 12500 * (Real.pi^2*(d:ℝ)^2)^6)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : 3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6) = c * v^5 := by
    dsimp [c]
    ring
  rw [he, Real.sqrt_mul hc]
  congr 1
  rw [show v^(5:ℕ) = v^(5:ℝ) by norm_num [Real.rpow_natCast],
    Real.sqrt_eq_rpow, ← Real.rpow_mul hv]
  norm_num

include h0 in
theorem stageRisk_nonneg (s : BayesStage I A T d) : 0 ≤ stageRisk P s := by
  unfold stageRisk mvar Ex pexp
  exact div_nonneg (Finset.sum_nonneg fun θ _ => mul_nonneg (s.nonneg θ)
    (Finset.sum_nonneg fun x _ => mul_nonneg
      (prodMass_nonneg' (P θ) (h0 θ) x) (sq_nonneg _)))
    (Finset.sum_nonneg fun θ _ => s.nonneg θ)

theorem stageRisk_unnormalize (s : BayesStage I A T d) :
    Vs s.weight * stageRisk P s = mvar P s.weight s.target := by
  by_cases hm : Vs s.weight = 0
  · have hz : ∀ θ, s.weight θ = 0 := fun θ =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => s.nonneg j)).mp hm θ (mem_univ θ)
    simp [hm,mvar,Ex,hz]
  · unfold stageRisk
    field_simp

include h0 h1 in
theorem stage_info_nonneg (s : BayesStage I A T d) : 0 ≤ stageJ P s :=
  info_nonneg P h0 h1 _ s.paid s.weight rfl s.nonneg

include h0 in
theorem stage_posterior_energy_nonneg (s : BayesStage I A T d) : 0 ≤ stageE P s := by
  unfold stageE posteriorEnergy
  exact Finset.sum_nonneg fun θ _ => mul_nonneg (s.nonneg θ)
    (Finset.sum_nonneg fun i _ => pinfl_nonneg (P θ) (h0 θ) s.target i)

theorem stage_risk_drops (hd : 0 < d) (s : BayesStage I A T d) :
    0 ≤ localDrop (stageNext P h0 h1 hd)
      (fun z => Vs z.weight * stageRisk P z) s := by
  simp only [stageRisk_unnormalize]
  cases he : stageChoice P h0 h1 hd s with
  | none => simp [localDrop,stageNext,he]
  | some j =>
    simp only [localDrop,stageNext,he,Option.map_some, BayesStage.child]
    exact sub_nonneg.mpr (bayes_section_risk_nonincrease P h0 h1
      s.weight s.nonneg s.target j.val)

def useStageEnergy (hd : 0 < d) (s : BayesStage I A T d) : Bool := by
  classical
  exact decide (stageRateE d * (Vs s.weight * stageRisk P s ^ ((5:ℝ)/2))
    ≤ localDrop (stageNext P h0 h1 hd) (stageE P) s)

theorem stage_actual_charges (hd : 0 < d) (s : BayesStage I A T d) :
    stageRateE d * (Vs s.weight * (if useStageEnergy P h0 h1 hd s then stageRisk P s else 0)^((5:ℝ)/2))
        ≤ localDrop (stageNext P h0 h1 hd) (stageE P) s ∧
    stageRateJ d * (Vs s.weight * (if useStageEnergy P h0 h1 hd s then 0 else stageRisk P s)^((3:ℝ)))
        ≤ localDrop (stageNext P h0 h1 hd) (stageJ P) s := by
  classical
  have hv := stageRisk_nonneg P h0 s
  have zeroE : (0:ℝ)^((5:ℝ)/2) = 0 := Real.zero_rpow (by norm_num)
  have zeroJ : (0:ℝ)^((3:ℝ)) = 0 := Real.zero_rpow (by norm_num)
  cases he : stageChoice P h0 h1 hd s with
  | none =>
    have hr0 := stageChoice_stop P h0 h1 hd s he
    have hrPos : 0 ≤ mvar P s.weight s.target := by
      rw [← stageRisk_unnormalize P s]
      exact mul_nonneg (Finset.sum_nonneg fun θ _ => s.nonneg θ) hv
    have hr := le_antisymm hr0 hrPos
    simp [stageRisk,hr,zeroE,zeroJ,localDrop,stageNext,he]
  | some j =>
    have hr : 0 < mvar P s.weight s.target := by
      by_contra! h
      simp [stageChoice,not_lt.mpr h] at he
    have hm := Vs_pos_of_var P s.weight s.nonneg s.target 0 (by simpa using hr)
    have hIE : 0 ≤ localDrop (stageNext P h0 h1 hd) (stageE P) s := by
      simp only [localDrop,stageNext,he,Option.map_some,stageE,BayesStage.child]
      rw [posteriorEnergy_read_delta P h1,sub_sub_cancel]
      exact Finset.sum_nonneg fun θ _ => mul_nonneg (s.nonneg θ)
        (pinfl_nonneg (P θ) (h0 θ) s.target j.val)
    have hIJ : 0 ≤ localDrop (stageNext P h0 h1 hd) (stageJ P) s := by
      simp only [localDrop,stageNext,he,Option.map_some,stageJ,BayesStage.child]
      rw [info_chain P h0 h1 s.paid j.val j.property.1 s.weight s.nonneg hm,sub_sub_cancel]
      exact (Finset.sum_nonneg fun θ _ => mul_nonneg (s.nonneg θ) (sq_nonneg _)).trans
        (kl_sum_ge P h0 h1 s.weight s.nonneg hm j.val)
    have hD := j.property.2
    change (Vs s.weight * Real.sqrt (3*(stageRisk P s/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
        _ - (∑ b,posteriorEnergy P (upd P s.weight j.val b) (sect s.target j.val b))) ∨
      Vs s.weight*(stageRisk P s^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2)) <
        _ - (∑ b,Info P (insert j.val s.paid) (upd P s.weight j.val b)) at hD
    rw [sqrt_stage_rate _ hv d hd] at hD
    have H :
        stageRateE d * (Vs s.weight * stageRisk P s ^ ((5:ℝ)/2)) ≤
          localDrop (stageNext P h0 h1 hd) (stageE P) s ∨
        stageRateJ d * (Vs s.weight * stageRisk P s ^ ((3:ℝ))) <
          localDrop (stageNext P h0 h1 hd) (stageJ P) s := by
      rcases hD with hE | hJ
      · left
        simpa [localDrop,stageNext,he,stageE,BayesStage.child,mul_left_comm] using hE
      · right
        have hnum : stageRisk P s ^ ((3:ℝ)) = stageRisk P s ^ (3:ℕ) := by
          norm_num [Real.rpow_natCast]
        rw [hnum]
        have heq : stageRateJ d * (Vs s.weight * stageRisk P s ^ (3:ℕ)) =
          Vs s.weight * (stageRisk P s^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2)) := by
          unfold stageRateJ
          rw [div_eq_mul_inv,div_eq_mul_inv]
          ring
        rw [heq]
        simpa only [localDrop,stageNext,he,Option.map_some,stageJ,BayesStage.child] using hJ
    by_cases hc : stageRateE d * (Vs s.weight * stageRisk P s ^ ((5:ℝ)/2)) ≤
        localDrop (stageNext P h0 h1 hd) (stageE P) s
    · exact ⟨by simpa [useStageEnergy,hc] using hc,
        by simpa [useStageEnergy,hc,zeroJ] using hIJ⟩
    · exact ⟨by simpa [useStageEnergy,hc,zeroE] using hIE,
        by simpa [useStageEnergy,hc] using (H.resolve_left hc).le⟩

end
end Nightfall.GEv6.LatentProjection
