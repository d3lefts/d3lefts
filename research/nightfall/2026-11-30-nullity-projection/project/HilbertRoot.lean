import GaussianRank
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace Nightfall.BinaryCharacterV1
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalarization_budget (p : Poly I E) (d : ℕ) (B : ℝ)
    (hp : Degree d p) (hb : Bounded p B) (hd : 0<d) (u : E) :
    (∑ i,rootInfluence (fun S=>inner ℝ u (p S)) i)≤D d*B*‖u‖ := by
  have hdegree : Degree d (fun S=>inner ℝ u (p S)) := by
    intro S hS; rw [hp S hS,inner_zero_right]
  have hbound : Bounded (fun S=>inner ℝ u (p S)) (‖u‖*B) := by
    intro x hx
    rw [scalarization_eval,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _))
  have h := scalar_root_unconditional (fun S=>inner ℝ u (p S)) d (‖u‖*B) hd hdegree hbound
  simpa [mul_assoc,mul_comm,mul_left_comm] using h

/-- Pointwise comparison needed for the Gaussian averaging argument.
This Cauchy-Schwarz bound replaces spectral diagonalization: it applies
to any coefficient family, with the same exact rank constant. -/
theorem root_cauchy (p : Poly I E) (i : I) (u : E) :
    (∑ S : Finset I with i∈S,‖p S‖*|inner ℝ u (p S)|) ≤
      rootInfluence p i*rootInfluence (fun S=>inner ℝ u (p S)) i := by
  classical
  let U := (univ : Finset (Finset I)).filter (fun S=>i∈S)
  have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun S=>‖p S‖) (fun S=>|inner ℝ u (p S)|)
  simp only [sq_abs] at h
  have hR := rootInfluence_sq p i
  have hS := rootInfluence_sq (fun S=>inner ℝ u (p S)) i
  simp only [influence,Real.norm_eq_abs,sq_abs] at hS
  have hn : 0≤rootInfluence p i*rootInfluence (fun S=>inner ℝ u (p S)) i := by
    exact mul_nonneg (rootInfluence_nonneg _ _) (rootInfluence_nonneg _ _)
  have hsum : 0≤∑ S∈U,‖p S‖*|inner ℝ u (p S)| := by positivity
  have hsq : (∑ S∈U,‖p S‖*|inner ℝ u (p S)|)^2 ≤
      (rootInfluence p i*rootInfluence (fun S=>inner ℝ u (p S)) i)^2 := by
    rw [mul_pow,hR,hS]
    exact h
  exact (sq_le_sq₀ hsum hn).mp hsq

theorem scalar_root_point_bound (p : Poly I E) (i : I) (u : E) :
    rootInfluence (fun S=>inner ℝ u (p S)) i≤‖u‖*rootInfluence p i := by
  have hn := rootInfluence_nonneg (fun S=>inner ℝ u (p S)) i
  have hm : 0≤‖u‖*rootInfluence p i := mul_nonneg (norm_nonneg _) (rootInfluence_nonneg _ _)
  apply (sq_le_sq₀ hn hm).mp
  rw [mul_pow,rootInfluence_sq,rootInfluence_sq]
  unfold influence
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [Real.norm_eq_abs,← mul_pow]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm _ _)

section FiniteHilbert
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def scalarRootAt (p : Poly I E) (i : I) (u : E) : ℝ :=
  rootInfluence (fun S=>inner ℝ u (p S)) i

theorem scalarRootAt_continuous (p : Poly I E) (i : I) :
    Continuous (scalarRootAt p i) := by
  unfold scalarRootAt rootInfluence influence
  fun_prop

theorem scalarRootAt_integrable (p : Poly I E) (i : I) :
    Integrable (fun u : E=>scalarRootAt p i u*gaussianWeight u) := by
  apply ((gaussian_radial_integrable (E:=E)).const_mul (rootInfluence p i)).mono'
  · exact ((scalarRootAt_continuous p i).mul (by unfold gaussianWeight; fun_prop)).aestronglyMeasurable
  · filter_upwards with u
    have h := mul_le_mul_of_nonneg_right (scalar_root_point_bound p i u)
      (Real.exp_nonneg (-‖u‖^2))
    have h0 : 0≤scalarRootAt p i u*gaussianWeight u := mul_nonneg (rootInfluence_nonneg _ _) (Real.exp_nonneg _)
    simpa [Real.norm_eq_abs,abs_of_nonneg h0,scalarRootAt,gaussianWeight,mul_assoc,mul_comm,mul_left_comm] using h

theorem integrated_root_lower (p : Poly I E) (i : I) :
    rootInfluence p i*(Real.sqrt Real.pi)^(Module.finrank ℝ E-1)≤
      ∫ u : E,scalarRootAt p i u*gaussianWeight u := by
  classical
  let a := rootInfluence p i
  let c := (Real.sqrt Real.pi)^(Module.finrank ℝ E-1)
  by_cases ha : a=0
  · simp only [a] at ha
    rw [ha,zero_mul]
    apply integral_nonneg
    intro u
    exact mul_nonneg (rootInfluence_nonneg _ _) (Real.exp_nonneg _)
  have hapos : 0<a := lt_of_le_of_ne (rootInfluence_nonneg _ _) (Ne.symm ha)
  let U := (univ : Finset (Finset I)).filter (fun S=>i∈S)
  have hl : Integrable (fun u : E=>∑ S∈U,‖p S‖*(|inner ℝ u (p S)|*gaussianWeight u)) :=
    integrable_finset_sum _ (fun S _=>(gaussian_coordinate_integrable (p S)).const_mul _)
  have hr := (scalarRootAt_integrable p i).const_mul a
  have h := integral_mono hl hr (fun u=>by
    rw [← Finset.sum_mul]
    convert mul_le_mul_of_nonneg_right (root_cauchy p i u) (Real.exp_nonneg (-‖u‖^2)) using 1 <;>
      (simp [a,scalarRootAt,gaussianWeight,U] <;> ring))
  rw [integral_finset_sum _ (fun S _=>(gaussian_coordinate_integrable (p S)).const_mul _)] at h
  simp_rw [integral_const_mul,gaussian_coordinate_integral] at h
  have hsum : (∑ S∈U,‖p S‖*(‖p S‖*c))=a^2*c := by
    rw [← rootInfluence_sq p i]
    simp only [a,rootInfluence_sq,influence]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    ring
  change (∑ S∈U,‖p S‖*(‖p S‖*c))≤a*(∫ u : E,scalarRootAt p i u*gaussianWeight u) at h
  rw [hsum,pow_two,mul_assoc] at h
  exact le_of_mul_le_mul_left h hapos

/-- Exact Hilbert root-sum constant from Theorem 6.1.
All averaging identities are derived in GaussianRank, not hypotheses. -/
theorem hilbert_root_sum (p : Poly I E) (d : ℕ) (B : ℝ)
    (hp : Degree d p) (hb : Bounded p B) (hd : 0<d) :
    (∑ i,rootInfluence p i)≤D d*B/sphereA (Module.finrank ℝ E) := by
  let r := Module.finrank ℝ E
  let c := (Real.sqrt Real.pi)^(r-1)
  let N := ∫ u : E,‖u‖*gaussianWeight u
  have hc : 0<c := by dsimp [c]; positivity
  have hN : 0<N := by
    dsimp [N]
    rw [gaussian_radial_integral]
    positivity
  have ha : 0<sphereA r := sphereA_pos r Module.finrank_pos
  have hrel : sphereA r*N=c := radial_times_sphereA (E:=E)
  have h1 : (∑ i,rootInfluence p i)*c≤
      ∑ i,∫ u : E,scalarRootAt p i u*gaussianWeight u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _=>integrated_root_lower p i)
  have h2 : (∑ i,∫ u : E,scalarRootAt p i u*gaussianWeight u)≤D d*B*N := by
    rw [← integral_finset_sum _ (fun i _=>scalarRootAt_integrable p i)]
    have hh := integral_mono
      (integrable_finset_sum _ (fun i _=>scalarRootAt_integrable p i))
      ((gaussian_radial_integrable (E:=E)).const_mul (D d*B))
      (fun u=>by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (scalarization_budget p d B hp hb hd u)
          (Real.exp_nonneg (-‖u‖^2))).trans_eq (by unfold gaussianWeight; ring))
    rwa [integral_const_mul] at hh
  have h := h1.trans h2
  rw [← hrel,← mul_assoc] at h
  exact (le_div_iff₀ ha).mpr (le_of_mul_le_mul_right h hN)
end FiniteHilbert

/-- Gamma log-convexity yields the required rank scaling without
Stirling estimates or an asymptotic axiom. -/
theorem gamma_midpoint (x : ℝ) (hx : 0<x) :
    Real.Gamma (x+1/2)^2≤x*(Real.Gamma x)^2 := by
  have h := Real.convexOn_log_Gamma.2 (show x∈Set.Ioi (0:ℝ) from hx)
    (show x+1∈Set.Ioi (0:ℝ) from by positivity)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul,Function.comp_apply] at h
  rw [show (1/2:ℝ)*x+1/2*(x+1)=x+1/2 by ring] at h
  have hlog : 2*Real.log (Real.Gamma (x+1/2))≤
      Real.log (Real.Gamma x)+Real.log (Real.Gamma (x+1)) := by linarith
  have hh := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add,Real.exp_mul,Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),
    Real.exp_log (Real.Gamma_pos_of_pos hx),Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),
    Real.rpow_natCast,Real.Gamma_add_one hx.ne'] at hh
  nlinarith

theorem sphereA_inv_sq_bound (r : ℕ) (hr : 0<r) :
    (sphereA r)⁻¹^2≤Real.pi*(r:ℝ)/2 := by
  have hg := gamma_midpoint ((r:ℝ)/2) (by positivity)
  have hG : 0<Real.Gamma ((r:ℝ)/2) := Real.Gamma_pos_of_pos (by positivity)
  have hG' : 0<Real.Gamma (((r:ℝ)+1)/2) := Real.Gamma_pos_of_pos (by positivity)
  unfold sphereA
  rw [inv_div,mul_pow,Real.sq_sqrt Real.pi_nonneg,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hG)).2
  have he : ((r:ℝ)+1)/2=(r:ℝ)/2+1/2 := by ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hg Real.pi_nonneg]

end
end Nightfall.BinaryCharacterV1
