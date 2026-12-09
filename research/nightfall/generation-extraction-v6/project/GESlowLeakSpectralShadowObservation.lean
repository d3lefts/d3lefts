import GESlowLeakSpectralShadowRule
import GEQuadraticQueryTransfer

namespace Nightfall.GEv6
open Finset Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- Orthogonality to the low-order coordinate observables gives the
moment premise of the sharp spectral-shadow rule. The likelihood-ratio
projection is represented by its centered function D. -/
theorem projected_density_moment_agreement (p q D : (I → A) → ℝ) (K : ℕ)
    (hproj : ∀ (S : Finset I), S.card ≤ K → ∀ g : (I → A) → ℝ,
      DependsOn S g → (∑ x,(p x-q x*(1+D x))*g x)=0) :
    LocalMomentAgreement p (fun x => q x*(1+D x)) K := by
  intro S hS g hg
  unfold expectation
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [sub_mul] using hproj S hS g hg

theorem map_stops_eval_73 (G : ℝ → ℝ) (r : ReadTree I A) (x : I → A) :
    evalRead (fun i (y : I → A) => y i) x (QuadraticTransfer.mapStops G r) =
      G (evalRead (fun i (y : I → A) => y i) x r) := by
  induction r with
  | stop => rfl
  | read i next ih => exact ih (x i)

/-- L3 on the literal paid observation model. Clipping the reference tree
retains the depth and does not worsen its loss before transfer. -/
theorem projected_density_observation_rule (p q D : (I → A) → ℝ) (d n : ℕ) (τ : ℝ)
    (h0 : ∀ x,0≤q x) (h1 : ∑ x,q x=1) (hz : ∑ x,q x*D x=0)
    (hproj : ∀ (S : Finset I), S.card ≤ max (2*d) (d+n) → ∀ g : (I → A) → ℝ,
      DependsOn S g → (∑ x,(p x-q x*(1+D x))*g x)=0)
    (hcost : ObservationCostAt q d τ n) :
    ObservationCostAt p d (τ+Real.sqrt (∑ x,q x*(D x)^2)/2) n := by
  intro f hf hd
  obtain ⟨r,hr,hR⟩ := hcost f hf hd
  let rr := QuadraticTransfer.mapStops Mix.clipUnit r
  have hrr : Fits n rr := QuadraticTransfer.map_stops_fits _ n r hr
  have hB (x : I → A) : 0 ≤ evalRead (fun i (y : I → A) => y i) x rr ∧
      evalRead (fun i (y : I → A) => y i) x rr ≤ 1 := by
    rw [show rr=QuadraticTransfer.mapStops Mix.clipUnit r from rfl, map_stops_eval_73]
    unfold Mix.clipUnit
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hRq : treeLoss (fun i x => x i) f q rr ≤ τ := by
    rw [treeLoss_eq_original_mse] at hR ⊢
    simp_rw [show rr=QuadraticTransfer.mapStops Mix.clipUnit r from rfl, map_stops_eval_73]
    have haux := QuadraticTransfer.clipped_affine_inverse_mse q f
      (fun x => evalRead (fun i y => y i) x r) 1 τ h0 hf (by norm_num)
      (by simpa only [one_mul,sub_self,zero_div,add_zero,one_pow] using hR)
    simpa only [sub_self,zero_div,sub_zero,div_one] using haux
  have hT := spectral_shadow_tree_risk p q D d n h0 h1 hz
    (projected_density_moment_agreement p q D _ hproj) f hf hd rr hrr hB
  exact ⟨rr,hrr,by linarith [(le_abs_self _).trans hT]⟩

end
end Nightfall.GEv6
