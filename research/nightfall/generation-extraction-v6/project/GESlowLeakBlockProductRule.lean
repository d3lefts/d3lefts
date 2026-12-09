import GESlowLeakObservationCost
import GERegroup
import GELatentProjectionSharpSchedule
import GEQuadraticQueryTransfer

namespace Nightfall.GEv6
open Finset Classical Nightfall.GEv6.Regroup Nightfall.GEv6.LatentProjection Nightfall.GEv6.Het
open Nightfall.Route1Polylog Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Mixture
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.Influence
noncomputable section
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Nonempty A]

/-- L4: the pure-product schedule on the block view has precisely zero
latent information cost; expand every block read into its original rows. -/
theorem independent_block_observation_rule (blk : I → J)
    (p : (I → A) → ℝ) (hp : ∀ x,0≤p x)
    (hprod : ProductAllowedH (blockLaw blk p))
    (b d : ℕ) (hb : ∀ j,(univ.filter (fun i => blk i=j)).card≤b)
    (hd : 0<d) (τ : ℝ) (hτ : 0<τ) :
    ObservationCostAt p d τ
      (b*⌊scheduleEnergyConstant*((d:ℝ)^7/τ^((3:ℝ)/2))⌋₊) := by
  let H : ℝ := scheduleEnergyConstant*((d:ℝ)^7/τ^((3:ℝ)/2))
  have hH : 0≤H := mul_nonneg schedule_constants_positive.1.le (by positivity)
  obtain ⟨P,hP0,hP1,hP⟩ := hprod
  let Q := fun j => pushMass (tagB blk j) (P j)
  have hQ0 : ∀ j a,0≤Q j a := fun j a => pushMass_nonneg _ (hP0 j) a
  have hQ1 : ∀ j,∑ a,Q j a=1 := fun j => (pushMass_total _ _).trans (hP1 j)
  let V : Unit → J → (I → A) → ℝ := fun _ => Q
  let w : Unit → ℝ := fun _ => 1
  have hw : ∑ θ,w θ=1 := by simp [w]
  have hJ : mutInfo V w=0 := by
    rw [mutInfo_eq V (fun _ => hQ1) w hw]
    simp [V,w]
  intro f hf hdeg
  let F : (J → I → A) → ℝ := fun z => f (fun i => z (blk i) i)
  obtain ⟨q,t,ht,hr,hcost⟩ := fixed_decomposition_sharp_schedule V
    (fun _ => hQ0) (fun _ => hQ1) w (fun _ => zero_le_one) hw F (fun z => hf _)
    d hd (deg_block_regroup blk hdeg) τ hτ
  have hq : q≤⌊H⌋₊ := by
    apply (Nat.le_floor_iff hH).2
    simpa only [hJ,mul_zero,zero_div,add_zero,H] using hcost
  have hF (x : I → A) : F (tagMap (tagB blk) (restrictB blk x)) = f x := by
    simp [F,tagMap,tagB,restrictB]
  let t' := compileBlocks blk t
  have ht' (x : I → A) : t'.queries x≤b*⌊H⌋₊ :=
    (compileBlocks_queries blk b hb t x).trans (Nat.mul_le_mul_left b ((ht _).trans hq))
  have hmass : pushMass (tagMap (tagB blk)) (blockLaw blk p)=prodMass Q := by
    rw [hP,pushMass_prodH]
    rfl
  have hErr : (∑ x,p x*(f x-t'.eval x)^2) ≤ τ := by
    have he : ∑ x,p x*(f x-t'.eval x)^2 =
        ∑ z,pushMass (tagMap (tagB blk)) (blockLaw blk p) z * (F z-t.eval z)^2 := by
      rw [sum_pushMass_mul]
      refine Fintype.sum_equiv (blockEquiv blk) _ _ (fun x => ?_)
      simp only [blockEquiv_apply,t',compileBlocks_eval,hF]
      rfl
    rw [he,hmass]
    simpa [Ex,V,w,pexp] using hr
  refine ⟨generalBoundedClip _ t',general_bounded_clip_fits _ _,?_⟩
  rw [treeLoss_eq_original_mse]
  change (∑ x,p x*(f x-evalRead (fun i (y : I → A) => y i) x (generalBoundedClip (b*⌊H⌋₊) t'))^2)≤τ
  simp_rw [fun x => general_bounded_clip_eval t' x (b*⌊H⌋₊) (ht' x)]
  have h := QuadraticTransfer.clipped_affine_inverse_mse p f (fun x => t'.eval x)
    1 τ hp hf (by norm_num)
    (by simpa only [one_mul,sub_self,zero_div,add_zero,one_pow] using hErr)
  simpa only [sub_self,zero_div,sub_zero,div_one] using h

end
end Nightfall.GEv6
