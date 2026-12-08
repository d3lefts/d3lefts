import GELatentProjectionFrozenTransport
import GELatentProjectionPosteriorEnergy

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

/-- Actual product-mixture history, legal paid read, unnormalized energy
and information charges. The risk used for selection is conditional. -/
theorem reached_bayes_read_drift
    (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
    (h1 : ∀ θ i,∑ a,P θ i a=1) (B : Finset I)
    (w : T → ℝ) (hw : ∀ θ,0 ≤ w θ) (hm : 0 < Vs w)
    (g : (I → A) → ℝ) (hB : ∀ i ∈ B, Inv g i)
    (hb : ∀ x,0 ≤ g x ∧ g x ≤ 1)
    (d : ℕ) (hd : 0 < d) (hdeg : HasProdDegreeLE g d)
    (hr : 0 < mvar P w g) :
    let v := mvar P w g / Vs w
    ∃ j, j ∉ B ∧ (
      Vs w*Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
        posteriorEnergy P w g - ∑ b,posteriorEnergy P (upd P w j b) (sect g j b) ∨
      Vs w*(v^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2)) <
        Info P B w - ∑ b,Info P (insert j B) (upd P w j b)) := by
  classical
  dsimp only
  let v := mvar P w g / Vs w
  let S := Qd P B
  let π := fun θ => w θ / Vs w
  have hπ0 (θ : T) : 0 ≤ π θ := div_nonneg (hw θ) hm.le
  have hπ1 : ∑ θ,π θ=1 := by
    dsimp [π]
    rw [← Finset.sum_div]
    exact div_self hm.ne'
  have hh0 (θ : T) (i : I) (a : A) : 0 ≤ S θ i a := by
    unfold S Qd
    split_ifs
    all_goals first | exact h0 θ i a | norm_num
  have hh1 (θ : T) (i : I) : ∑ a,S θ i a=1 := by
    by_cases hi : i ∈ B
    · simp [S,Qd,hi]
    · simp only [S,Qd,if_neg hi]
      exact h1 θ i
  have hv : 0 < v := div_pos hr hm
  have hv1 : v ≤ 1 := by
    apply (div_le_iff₀ hm).mpr
    have hs := mixture_risk_le_constant P h1 w hw g 0
    have hp : Ex P w (fun x => (g x-0)^2) ≤ Ex P w (fun _ => 1) :=
      Ex_mono P w hw h0 _ _ (fun x => by
        simp only [sub_zero]
        nlinarith [(hb x).1,(hb x).2,mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)])
    rw [Ex_const P h1,one_mul] at hp
    simpa only [one_mul] using hs.trans hp
  have hvdef : v = ∑ θ,π θ*pexp (S θ) (fun x => (g x-∑ η,π η*pexp (S η) g)^2) := by
    have h := mvar_eq S w hm g
    rw [show mvar S w g = mvar P w g from frozen_rows_mvar_eq P h1 B w g hB] at h
    apply (div_eq_iff hm.ne').mpr
    rw [h]
    ring
  obtain ⟨j,hj,hdrift⟩ := unread_actual_posterior_energy_or_information
    S hh0 hh1 π hπ0 hπ1 g d hd hdeg hb B hB
    (fun _ a => if a = (aStar : A) then 1 else 0)
    (fun i hi θ => by funext a; simp [S,Qd,hi]) v hv hv1 hvdef
  refine ⟨j,hj,?_⟩
  have hrow (θ : T) : S θ j = P θ j := by funext a; simp [S,Qd,hj]
  have hq : qmix S π j = qmix P w j := by
    funext a
    unfold qmix
    have hVs : Vs π = 1 := hπ1
    rw [hVs,div_one]
    simp only [hrow]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro θ _
    dsimp [π]
    ring
  have hscale (f : T → ℝ) : Vs w*(∑ θ,π θ*f θ) = ∑ θ,w θ*f θ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun θ _ => by
      dsimp [π]
      field_simp [hm.ne']
  rcases hdrift with hE | hJ
  · left
    rw [posteriorEnergy_read_delta P h1,sub_sub_cancel]
    have h := mul_le_mul_of_nonneg_left hE hm.le
    simp_rw [show ∀ θ, pinfl (S θ) g j = pinfl (P θ) g j from
      fun θ => frozen_rows_pinfl_unread_eq P h1 θ B g hB j hj, hscale] at h
    exact h
  · right
    rw [info_chain P h0 h1 B j hj w hw hm,sub_sub_cancel]
    have h := mul_lt_mul_of_pos_left hJ hm
    simp_rw [hrow,hq,hscale] at h
    exact h

end
end Nightfall.GEv6.LatentProjection
