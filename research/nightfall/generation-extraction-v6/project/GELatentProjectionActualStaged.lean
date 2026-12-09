import GELatentProjectionStageCharges
import GELatentProjectionShiftedHalving

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

def stageRadius (j : ℕ) : ℝ := (1/4:ℝ)/(2:ℝ)^j

def stageLength (d : ℕ) (J0 : ℝ) (j : ℕ) : ℕ :=
  ⌈max 1 (max ((d:ℝ)*stageRadius j /
    (stageRateE d * (stageRadius j/4)^((5:ℝ)/2)))
    (J0 / (stageRateJ d * (stageRadius j/4)^((3:ℝ)))))⌉₊

def stagedDepth (d : ℕ) (J0 : ℝ) (N : ℕ) : ℕ :=
  ∑ j ∈ range N, stageLength d J0 j

variable (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
  (h1 : ∀ θ i,∑ a,P θ i a=1) {d : ℕ}

theorem stage_radius_positive (j : ℕ) : 0 < stageRadius j := by
  unfold stageRadius
  positivity

theorem stage_energy_rate_positive (hd : 0 < d) : 0 < stageRateE d := by
  have hh : (0:ℝ) < d := by exact_mod_cast hd
  unfold stageRateE
  positivity

theorem stage_information_rate_positive (hd : 0 < d) : 0 < stageRateJ d := by
  have hh : (0:ℝ) < d := by exact_mod_cast hd
  unfold stageRateJ
  positivity

theorem stage_length_legal (J0 : ℝ) (j : ℕ) :
    0 < stageLength d J0 j ∧
      (d:ℝ)*stageRadius j/(stageRateE d*(stageRadius j/4)^((5:ℝ)/2)) ≤ stageLength d J0 j ∧
      J0/(stageRateJ d*(stageRadius j/4)^((3:ℝ))) ≤ stageLength d J0 j := by
  let E := (d:ℝ)*stageRadius j/(stageRateE d*(stageRadius j/4)^((5:ℝ)/2))
  let J := J0/(stageRateJ d*(stageRadius j/4)^((3:ℝ)))
  have h : max 1 (max E J) ≤ (stageLength d J0 j : ℝ) := Nat.le_ceil _
  have h1 : (1:ℝ) ≤ stageLength d J0 j := (le_max_left _ _).trans h
  exact ⟨by exact_mod_cast (show (0:ℝ) < stageLength d J0 j by linarith),
    (le_max_left E J).trans ((le_max_right _ _).trans h),
    (le_max_right E J).trans ((le_max_right _ _).trans h)⟩

include h0 h1 in
theorem stage_initial_risk (s : BayesStage I A T d) (hm : Vs s.weight = 1) :
    mvar P s.weight s.target ≤ 1/4 := by
  refine (mixture_risk_le_constant P h1 s.weight s.nonneg s.target (1/2)).trans ?_
  have h := Ex_mono P s.weight s.nonneg h0
    (fun x => (s.target x-1/2)^2) (fun _ => (1/4:ℝ))
    (fun x => by
      nlinarith [(s.bounded x).1,(s.bounded x).2,
        mul_nonneg (s.bounded x).1 (sub_nonneg.mpr (s.bounded x).2)])
  simpa [Ex_const P h1,hm] using h

theorem stage_information_frontier_bound (hd : 0 < d) (s : BayesStage I A T d) (n : ℕ) :
    frontierSum (stageNext P h0 h1 hd) (stageJ P) n s ≤ stageJ P s := by
  have hloc (z : BayesStage I A T d) :
      0 ≤ localDrop (stageNext P h0 h1 hd) (stageJ P) z := by
    refine le_trans ?_ (stage_actual_charges P h0 h1 hd z).2
    apply mul_nonneg (stage_information_rate_positive hd).le
    exact mul_nonneg (Finset.sum_nonneg fun θ _ => z.nonneg θ)
      (Real.rpow_nonneg (by split <;> simp [stageRisk_nonneg P h0]) _)
  have hanti : Antitone (fun k => frontierSum (stageNext P h0 h1 hd) (stageJ P) k s) :=
    antitone_nat_of_succ_le fun k => frontier_risk_nonincrease _ _ hloc k s
  exact hanti (Nat.zero_le n)

include h0 h1 in
theorem actual_staged_tree_dyadic
    (hd : 0 < d) (s : BayesStage I A T d) (hm : Vs s.weight = 1) (N : ℕ) :
    let J0 := stageJ P s
    let q := stagedDepth d J0 N
    ∃ t : DTree I A, (∀ x,t.queries x ≤ q) ∧
      Ex P s.weight (fun x => (s.target x-t.eval x)^2) ≤ stageRadius N := by
  dsimp only
  let next := stageNext P h0 h1 hd
  let R := fun z : BayesStage I A T d => Vs z.weight * stageRisk P z
  let V := fun n => frontierSum next R n s
  let J0 := stageJ P s
  let step := stageLength d J0
  refine ⟨stageTree P h0 h1 hd (stagedDepth d J0 N) s,
    stageTree_depth P h0 h1 hd _ s,?_⟩
  rw [stageTree_exact_risk]
  have hEq : (fun z : BayesStage I A T d => mvar P z.weight z.target) = R :=
    funext fun z => (stageRisk_unnormalize P z).symm
  rw [hEq]
  change V (∑ j ∈ range N,step j) ≤ _
  apply staged_dyadic_variance V step
  · change R s ≤ 1/4
    change Vs s.weight * stageRisk P s ≤ 1/4
    rw [stageRisk_unnormalize]
    exact stage_initial_risk P h0 h1 s hm
  · intro j _ hj
    let k := ∑ x ∈ range j,step x
    have hlen := stage_length_legal (d := d) J0 j
    have hEs : frontierSum next (stageE P) k s ≤ (d:ℝ)*V k := by
      rw [← frontier_const_mul]
      exact frontierSum_mono _ _ _ (fun z => by
        change posteriorEnergy P z.weight z.target ≤ (d:ℝ) * (Vs z.weight * stageRisk P z)
        rw [stageRisk_unnormalize]
        exact posteriorEnergy_le_degree_risk P h0 h1 z.weight z.nonneg z.target d z.degree) _ _
    rw [Finset.sum_range_succ]
    exact frontier_stage_halving_from_depth next (fun z => Vs z.weight) (stageRisk P)
      (stageE P) (stageJ P) (useStageEnergy P h0 h1 hd)
      (5/2:ℝ) d (stageRateE d) (stageRateJ d) J0 (stageRadius j) k (step j) s
      hlen.1 (by norm_num) (by positivity)
      (stage_energy_rate_positive hd) (stage_information_rate_positive hd) (stage_radius_positive j)
      (fun z => Finset.sum_nonneg fun θ _ => z.nonneg θ) hm
      (stageNext_mass P h0 h1 hd) (stageRisk_nonneg P h0)
      (stage_posterior_energy_nonneg P h0) (stage_info_nonneg P h0 h1)
      hj hEs (stage_information_frontier_bound P h0 h1 hd s k)
      (stage_risk_drops P h0 h1 hd) hlen.2.1 hlen.2.2
      (fun z => (stage_actual_charges P h0 h1 hd z).1)
      (fun z => (stage_actual_charges P h0 h1 hd z).2)

end
end Nightfall.GEv6.LatentProjection
