import SharpCount
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Nightfall.BinaryCharacterV1
open Finset MeasureTheory Real Set
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Work with unnormalized radial Gaussian volume instead of explicitly
normalizing spherical surface measure. For homogeneous degree-one
functions the two integrals have the same ratio. This proves precisely
the gamma constant of Theorem 6.1, without a covariance eigendecomposition. -/
def gaussianWeight {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  Real.exp (-‖x‖^2)

theorem abs_gaussian_integrable :
    Integrable (fun x : ℝ=>|x|*Real.exp (-x^2)) := by
  have h := Real.integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=1) (by norm_num) (by norm_num)
  simpa [Real.rpow_one,one_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] using h.norm

theorem abs_gaussian_integral :
    (∫ x : ℝ, |x|*Real.exp (-x^2))=1 := by
  let f := fun x : ℝ=>|x|*Real.exp (-x^2)
  have he : (∫ x in Iic (0:ℝ),f x)=∫ x in Ioi (0:ℝ),f x := by
    calc
      _ = ∫ x in Ioi (0:ℝ),f (-x) := by simpa using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun x _=>by simp [f])
  have hp : (∫ x in Ioi (0:ℝ),f x)=1/2 := by
    calc
      _ = ∫ x in Ioi (0:ℝ),x^(1:ℝ)*Real.exp (-x^(2:ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [f,abs_of_pos hx,Real.rpow_one,Real.rpow_two]
      _ = _ := by rw [integral_rpow_mul_exp_neg_rpow (by norm_num) (by norm_num)]; norm_num
  change (∫ x,f x)=1
  rw [← integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi abs_gaussian_integrable,
    compl_Ioi,he,hp]
  norm_num

section FiniteHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_radial_integrable [Nontrivial E] :
    Integrable (fun u : E=>‖u‖*gaussianWeight u) := by
  rw [show (fun u : E=>‖u‖*gaussianWeight u) =
      (fun x : ℝ=>x*Real.exp (-x^2)) ∘ (fun u : E=>‖u‖) from rfl,
    integrable_fun_norm_addHaar (volume : Measure E)]
  have h := Real.integrableOn_rpow_mul_exp_neg_rpow
      (p:=2) (s:=(Module.finrank ℝ E:ℝ)) (by positivity) (by norm_num)
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [smul_eq_mul]
  rw [Real.rpow_natCast,Real.rpow_two]
  have hdim : 0<Module.finrank ℝ E := Module.finrank_pos
  have he : Module.finrank ℝ E-1+1=Module.finrank ℝ E := by omega
  rw [← pow_succ,he]
  ring

theorem gaussian_radial_integral [Nontrivial E] :
    (∫ u : E, ‖u‖*gaussianWeight u)=
      (Real.sqrt Real.pi)^(Module.finrank ℝ E) *
        Real.Gamma (((Module.finrank ℝ E:ℝ)+1)/2) /
        Real.Gamma ((Module.finrank ℝ E:ℝ)/2) := by
  let r := Module.finrank ℝ E
  have hr : 0<r := Module.finrank_pos
  have hrad :
      (∫ x in Ioi (0:ℝ),x^(r-1) • (x*Real.exp (-x^2))) =
      (1/2)*Real.Gamma (((r:ℝ)+1)/2) := by
    calc
      _ = ∫ x in Ioi (0:ℝ),x^(r:ℝ)*Real.exp (-x^(2:ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [smul_eq_mul,Real.rpow_natCast,Real.rpow_two]
        rw [← mul_assoc,← pow_succ,show r-1+1=r by omega]
      _ = _ := integral_rpow_mul_exp_neg_rpow (by norm_num) (by positivity)
  have hball : (volume : Measure E).real (Metric.ball 0 1)=
      (Real.sqrt Real.pi)^r/Real.Gamma ((r:ℝ)/2+1) := by
    rw [Measure.real,InnerProductSpace.volume_ball]
    simp only [ENNReal.ofReal_one,one_pow,one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  change (∫ u : E,(fun x : ℝ=>x*Real.exp (-x^2)) ‖u‖)=_
  rw [integral_fun_norm_addHaar (volume : Measure E),hball]
  change r • ((Real.sqrt Real.pi)^r/Real.Gamma ((r:ℝ)/2+1)) •
    (∫ x in Ioi (0:ℝ),x^(r-1) • (x*Real.exp (-x^2)))=_
  rw [hrad,Real.Gamma_add_one (by positivity : (r:ℝ)/2≠0)]
  simp only [nsmul_eq_mul,smul_eq_mul]
  have hG : 0<Real.Gamma ((r:ℝ)/2) := Real.Gamma_pos_of_pos (by positivity)
  have hrr : (r:ℝ)≠0 := by positivity
  field_simp
  <;> ring

theorem gaussian_coordinate_integrable [Nontrivial E] (v : E) :
    Integrable (fun u : E=>|inner ℝ u v|*gaussianWeight u) := by
  apply (gaussian_radial_integrable (E:=E)).const_mul ‖v‖ |>.mono'
  · exact (by fun_prop : Continuous (fun u : E=>|inner ℝ u v|*gaussianWeight u)).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold gaussianWeight; positivity)]
    have h := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v)
      (Real.exp_nonneg (-‖u‖^2))
    simpa [gaussianWeight,mul_assoc,mul_comm,mul_left_comm] using h

/-- Coordinate Gaussian first moment in an orthonormal basis containing
the unit vector w. Product integration uses the actual Haar volume. -/
theorem gaussian_unit_coordinate [Nontrivial E] (w : E) (hw : ‖w‖=1) :
    (∫ u : E, |inner ℝ u w|*gaussianWeight u)=
      (Real.sqrt Real.pi)^(Module.finrank ℝ E-1) := by
  classical
  let S : Set E := {w}
  have ho : Orthonormal ℝ ((↑) : S→E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val=w := i.property
    have hj : j.val=w := j.property
    have he : i=j := Subtype.ext (hi.trans hj.symm)
    simp [hi,hj,he,real_inner_self_eq_norm_sq,hw]
  obtain ⟨U,b,hSU,hb⟩ := ho.exists_orthonormalBasis_extension
  let k : U := ⟨w,hSU (by simp [S])⟩
  have hbk : b k=w := congrFun hb k
  let e : (U→ℝ) ≃ᵐ E :=
    (EuclideanSpace.measurableEquiv U).symm.trans b.repr.symm.toContinuousLinearEquiv.toMeasurableEquiv
  have hm : MeasurePreserving e := by
    exact b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp U)
  have hcard : Fintype.card U=Module.finrank ℝ E := by
    exact (Module.finrank_eq_card_basis b.toBasis).symm
  let f : U→ℝ→ℝ := fun i x=>if i=k then |x|*Real.exp (-x^2) else Real.exp (-x^2)
  have hfun (x : U→ℝ) : |inner ℝ (e x) w|*gaussianWeight (e x)=∏ i,f i (x i) := by
    have hrepr : b.repr (e x)=toLp 2 x := by simp [e]
    have hi : inner ℝ (e x) w=x k := by
      rw [real_inner_comm,← hbk,← b.repr_apply_apply,hrepr]
      rfl
    have hn : ‖e x‖^2=∑ i,(x i)^2 := by
      rw [← b.repr.norm_map,hrepr,EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hi,gaussianWeight,hn,← Finset.sum_neg_distrib,Real.exp_sum]
    rw [← Finset.mul_prod_erase (f:=fun i=>f i (x i)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (f:=fun i=>Real.exp (-(x i)^2)) (Finset.mem_univ k)]
    simp only [f,if_pos rfl]
    have hp : ∏ i∈(univ : Finset U).erase k,
        (if i=k then |x i|*Real.exp (-(x i)^2) else Real.exp (-(x i)^2)) =
        ∏ i∈(univ : Finset U).erase k,Real.exp (-(x i)^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [hp]
    ring
  calc
    _ = ∫ x : U→ℝ,|inner ℝ (e x) w|*gaussianWeight (e x) :=
      (hm.integral_comp e.measurableEmbedding _).symm
    _ = ∫ x : U→ℝ, ∏ i,f i (x i) := integral_congr_ae (Filter.Eventually.of_forall hfun)
    _ = ∏ i,∫ x : ℝ,f i x := integral_fintype_prod_volume_eq_prod f
    _ = (Real.sqrt Real.pi)^(Module.finrank ℝ E-1) := by
      rw [← Finset.mul_prod_erase (f:=fun i=>∫ x : ℝ,f i x) (Finset.mem_univ k)]
      have hp (i : U) (hi : i∈(univ : Finset U).erase k) :
          (∫ x : ℝ,f i x)=Real.sqrt Real.pi := by
        simp only [f,if_neg (Finset.mem_erase.mp hi).1]
        simpa using integral_gaussian 1
      rw [show (∫ x : ℝ,f k x)=1 by simpa [f] using abs_gaussian_integral,one_mul]
      simp_rw [Finset.prod_congr rfl hp,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ,hcard]

theorem gaussian_coordinate_integral [Nontrivial E] (v : E) :
    (∫ u : E,|inner ℝ u v|*gaussianWeight u)=
      ‖v‖*(Real.sqrt Real.pi)^(Module.finrank ℝ E-1) := by
  by_cases hz : v=0
  · simp [hz]
  let w := ‖v‖⁻¹ • v
  have hn : 0<‖v‖ := norm_pos_iff.mpr hz
  have hw : ‖w‖=1 := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),ne_of_gt hn]
  have hv : ‖v‖ • w=v := by simp [w,smul_smul,ne_of_gt hn]
  conv_lhs => rw [← hv]
  simp only [real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg v),mul_assoc]
  rw [integral_const_mul,gaussian_unit_coordinate w hw]

theorem sphereA_pos (r : ℕ) (hr : 0<r) : 0<sphereA r := by
  unfold sphereA
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))

theorem radial_times_sphereA [Nontrivial E] :
    sphereA (Module.finrank ℝ E)*(∫ u : E,‖u‖*gaussianWeight u)=
      (Real.sqrt Real.pi)^(Module.finrank ℝ E-1) := by
  rw [gaussian_radial_integral]
  unfold sphereA
  let r := Module.finrank ℝ E
  have hr : 0<r := Module.finrank_pos
  have hp : 0<Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h1 : 0<Real.Gamma ((r:ℝ)/2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0<Real.Gamma (((r:ℝ)+1)/2) := Real.Gamma_pos_of_pos (by positivity)
  change _ = (Real.sqrt Real.pi)^(r-1)
  rw [show (Real.sqrt Real.pi)^r=(Real.sqrt Real.pi)^(r-1)*Real.sqrt Real.pi by
    rw [← pow_succ,show r-1+1=r by omega]]
  field_simp
  <;> ring

end FiniteHilbert
end
end Nightfall.BinaryCharacterV1
