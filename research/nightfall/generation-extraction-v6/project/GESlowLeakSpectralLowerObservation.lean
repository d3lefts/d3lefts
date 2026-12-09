import GESlowLeakSpectralLowerRule
import GEQuadraticQueryTransfer

namespace Nightfall.GEv6
open Finset Classical Nightfall.ProductSpace.RowBound
noncomputable section
variable {I L T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Add L] [Zero L]

theorem spectral_clip_bounded (r : ReadTree I Bool) :
    spectralBoundedLeaves (QuadraticTransfer.mapStops Mix.clipUnit r) := by
  induction r with
  | stop z =>
    change 0≤Mix.clipUnit z ∧ Mix.clipUnit z≤1
    unfold Mix.clipUnit
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  | read i next ih => exact ih

theorem spectral_clip_evaluates (r : ReadTree I Bool) (obs : I → T → Bool) (x : T) :
    evalRead obs x (QuadraticTransfer.mapStops Mix.clipUnit r) =
      Mix.clipUnit (evalRead obs x r) := by
  induction r with
  | stop => rfl
  | read i next ih => exact ih _

/-- The lower spectral rule against literal observation cost. The source
is a parity view W of the finite latent, with the conventional vanishing
means of all nontrivial characters. -/
theorem spectral_lower_observation_rule
    (W : T → I → Bool) (p : T → ℝ) (hp0 : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (χ : L → T → ℝ) (label : I → L)
    (hχ0 : ∀ x,χ 0 x=1)
    (hχmean : ∀ l≠0,(∑ x,p x*χ l x)=0)
    (hread : ∀ i x,χ (label i) x=if W x i then 1 else -1)
    (hmul : ∀ u i x,χ u x*χ (label i) x=χ (u+label i) x)
    (f : (I → Bool) → ℝ) (hf : ∀ x,0≤f x ∧ f x≤1)
    (d n : ℕ) (hd : HasProdDegreeLE f d) (τ B : ℝ) (hB : 0≤B)
    (hF : ∀ u≠0, |∑ x,p x*f (W x)*χ u x|≤B)
    (hObs : ObservationCostAt (sliceMass W p) d τ n) :
    (∑ x,p x*(f (W x)-∑ y,p y*f (W y))^2)-τ ≤ 2*(2:ℝ)^n*B := by
  let obs := fun i x => W x i
  let f' := fun x => f (W x)
  let μ := ∑ x,p x*f' x
  obtain ⟨r,hr,herr⟩ := hObs f hf hd
  have he (x : T) : evalRead (fun i (y : I → Bool) => y i) (W x) r = evalRead obs x r := by
    clear hr herr
    induction r with
    | stop => rfl
    | read i next ih => exact ih (W x i)
  rw [treeLoss_eq_original_mse,Extraction.sum_sliceMass_mul] at herr
  simp_rw [he] at herr
  let r' := QuadraticTransfer.mapStops Mix.clipUnit r
  have hfit : Fits n r' := QuadraticTransfer.map_stops_fits _ n r hr
  have hrisk : ∑ x,p x*(f' x-evalRead obs x r')^2 ≤ τ := by
    change ∑ x,p x*(f' x-evalRead obs x (QuadraticTransfer.mapStops Mix.clipUnit r))^2 ≤ τ
    simp_rw [spectral_clip_evaluates]
    have htmp := QuadraticTransfer.clipped_affine_inverse_mse p f'
      (fun x => evalRead obs x r) 1 τ hp0 (fun x => hf (W x)) (by norm_num)
      (by simpa only [f',one_mul,sub_self,zero_div,add_zero,one_pow] using herr)
    simpa only [sub_self,zero_div,sub_zero,div_one] using htmp
  have hcoef (l : L) : |∑ x,p x*(f' x-μ)*χ l x| ≤ B := by
    have heq : (∑ x,p x*(f' x-μ)*χ l x) = (∑ x,p x*f' x*χ l x)-μ*(∑ x,p x*χ l x) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [heq]
    by_cases hl : l=0
    · subst l
      simp only [hχ0,mul_one,hp1,one_mul]
      change |μ-μ| ≤ B
      simpa only [sub_self,abs_zero] using hB
    · rw [hχmean l hl,mul_zero,sub_zero]
      exact hF l hl
  exact parity_tree_spectral_variance_bound obs χ label hχ0 hread hmul p f'
    hp0 hp1 n B τ hB hcoef r' hfit (spectral_clip_bounded r) hrisk

end
end Nightfall.GEv6
