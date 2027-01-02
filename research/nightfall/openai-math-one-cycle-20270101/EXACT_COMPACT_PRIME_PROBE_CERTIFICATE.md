# Exact compact prime-return probe and native gamma contrast — 2027-01-02
Native Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and GLN 9924a353b78b2920c20fdf585ae0e302d6206451. Builds and independent leaf kernel replay passed for all 44 named audited endpoints in this batch (276 cumulative). Standard axioms only. Leaf replay exit zero: NativeNormalizedDivisor, NativeProbeWindow, ScaledProbeFamily, NativeGammaSignal, ExactMenuProbe, NativeCombSignal. The compact ternary menu now has exact isolated prime returns, all other prime-power terms vanish, and the actual strip transform is positive with inverse-width leverage. The genuine arithmetic comb is a finite sum of selected prime coefficients; equal degrees cancel the common gamma kernel. The full short-window asymptotic theorem, general Artin and automorphic claims are not yet end-to-end certified. Third-party generic contour source: latticedefect/unified-field-lean, 682fce3d91954471fd53fe5ed27e881efff7a4ec, not redistributed here.

## NativeNormalizedDivisor
```lean
import NativeGeneralFieldFormula
import NativeXiLocalCountBridge

noncomputable section
open NumberField Complex Set Filter
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
namespace Nightfall.V21.Dedekind

/-- Squaring and normalizing doubles the actual divisor exactly. -/
theorem normalizedNativeXi_divisor (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    MeromorphicOn.divisor (normalizedNativeXi ξ) univ =
      (2:ℕ) • MeromorphicOn.divisor ξ univ := by
  have h0 := native_xi_nonzero_zero K ξ hξ
  have hden : (2:ℂ)*ξ 0^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  have hmer : MeromorphicOn ξ univ := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hξ.entire).meromorphicOn
  have he : normalizedNativeXi ξ = fun z => ((2:ℂ)*ξ 0^2)⁻¹ • (ξ z^2) := by
    funext z
    unfold normalizedNativeXi
    rw [smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he, MeromorphicOn.divisor_fun_const_smul (inv_ne_zero hden),MeromorphicOn.divisor_fun_pow hmer]

theorem normalizedNativeXi_local_count (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ S : Finset ℂ,
      (∀ z ∈ S, normalizedNativeXi ξ z = 0 ∧ |z.im-t| ≤ 1) →
      ∑ z ∈ S, (xiDivisor (normalizedNativeXi ξ) z : ℝ) ≤ C*Real.log (|t|+2) := by
  obtain ⟨C,hC,hcount⟩ := native_xi_local_zero_count K ξ hξ
  refine ⟨2*C,by positivity,?_⟩
  intro t S hS
  have hh := hcount t S (fun z hz => ⟨(normalizedNativeXi_zeros K ξ hξ z).mp (hS z hz).1,(hS z hz).2⟩)
  unfold xiDivisor
  rw [normalizedNativeXi_divisor K ξ hξ]
  simp only [Function.locallyFinsuppWithin.coe_nsmul,Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
  rw [← Finset.mul_sum]
  nlinarith
#print axioms normalizedNativeXi_divisor
#print axioms normalizedNativeXi_local_count
end Nightfall.V21.Dedekind

```
## ActualProbeSmooth
```lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CompactRieszPositive
import ActualSincAverage
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Set MeasureTheory ComplexConjugate
open scoped Topology
namespace Nightfall.V21.Native

theorem sinc_contDiff_infty : ContDiff ℝ (⊤ : ℕ∞) Real.sinc := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    rw [Real.sinc_eq_dslope]
    obtain ⟨p,hp⟩ := Real.analyticAt_sin (x:=0)
    exact (hp.has_fpower_series_dslope_fslope).analyticAt.contDiffAt
  · have he : Real.sinc =ᶠ[𝓝 t] (fun x => Real.sin x/x) := by
      filter_upwards [(isOpen_ne.mem_nhds ht)] with x hx
      exact Real.sinc_of_ne_zero hx
    exact (Real.contDiff_sin.contDiffAt.div contDiffAt_id ht).congr_of_eventuallyEq he

theorem rieszFold_smooth (g : ℝ→ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (qs : List (ℝ×ℝ)) : ContDiff ℝ (⊤ : ℕ∞) (rieszFold g qs) := by
  induction qs with
  | nil => exact hg
  | cons q qs ih =>
    change ContDiff ℝ _ (rieszShift (rieszFold g qs) q.1 q.2)
    unfold rieszShift
    exact (ih.add (contDiff_const.mul (ih.comp (contDiff_id.sub contDiff_const)))).add
      (contDiff_const.mul (ih.comp (contDiff_id.add contDiff_const)))

theorem sechTest_smooth (g : ℝ→ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (sechTest g) := by
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.cosh ((1/2)*t)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hinv := hcos.inv (fun t => (Real.cosh_pos _).ne')
  have he : sechTest g = fun t => g t*((Real.cosh ((1/2)*t))⁻¹:ℝ) := by
    funext t
    unfold sechTest
    rw [← Complex.ofReal_mul,← Complex.ofReal_cosh,Complex.ofReal_inv,div_eq_mul_inv]
  rw [he]
  exact hg.mul (Complex.ofRealCLM.contDiff.comp hinv)

theorem sincTest_smooth (g : ℝ→ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (V : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sincTest g V) := by
  unfold sincTest
  exact hg.mul (Complex.ofRealCLM.contDiff.comp (sinc_contDiff_infty.comp (contDiff_const.mul contDiff_id)))

def realShiftedTest (g : ℝ→ℂ) (U : ℝ) : ℝ→ℝ :=
  fun t => (g t*Complex.exp (-(U:ℂ)*(t:ℂ)*Complex.I)).re

theorem realShiftedTest_even (g : ℝ→ℂ) (hs : ∀ t, g (-t)=conj (g t)) (U t : ℝ) :
    realShiftedTest g U (-t) = realShiftedTest g U t := by
  unfold realShiftedTest
  rw [hs,show -(U:ℂ)*((-t:ℝ):ℂ)*Complex.I = conj (-(U:ℂ)*(t:ℂ)*Complex.I) by simp,
    Complex.exp_conj,← map_mul]
  rfl

theorem realShiftedTest_smooth (g : ℝ→ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (U : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (realShiftedTest g U) := by
  unfold realShiftedTest
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => -(U:ℂ)*(t:ℂ)*Complex.I) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const
  exact Complex.reCLM.contDiff.comp (hg.mul h.cexp)

theorem realShiftedTest_compact (g : ℝ→ℂ) (hc : HasCompactSupport g) (U : ℝ) :
    HasCompactSupport (realShiftedTest g U) :=
  by
  apply hc.mono
  intro t ht hz
  exact ht (by simp [realShiftedTest,hz])

#print axioms sinc_contDiff_infty
#print axioms rieszFold_smooth
#print axioms sechTest_smooth
#print axioms sincTest_smooth
#print axioms realShiftedTest_even
#print axioms realShiftedTest_smooth
#print axioms realShiftedTest_compact
end Nightfall.V21.Native

```
## NativeProbeWindow
```lean
import NativeGeneralFieldFormula
import ActualProbeSmooth

noncomputable section
open Set MeasureTheory Complex ComplexConjugate
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

theorem realShiftedTest_isWindow (g : ℝ→ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ t, g (-t) = conj (g t)) (R U : ℝ)
    (hR : 0 < R) (hbound : ∀ t, g t ≠ 0 → |t| ≤ R) :
    IsWindow (Real.exp (2*R)) (realShiftedTest g U) := by
  refine ⟨realShiftedTest_smooth g hg U,realShiftedTest_even g hs U,?_⟩
  intro t ht
  rw [Real.log_exp] at ht
  have hzero : g t = 0 := by
    by_contra hne
    linarith [hbound t hne]
  simp [realShiftedTest,hzero]

/-- Exact bridge from the complex modulated Hermitian probe to the real
    even general test used by the actual native contour formula. -/
theorem realShiftedTest_mellin (g : ℝ→ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (U : ℝ) (z : ℂ) :
    mellinWindow (realShiftedTest g U) z =
      (stripTransform g (z-1/2-(U:ℂ)*I) +
        conj (stripTransform g (conj z-1/2-(U:ℂ)*I)))/2 := by
  let h : ℝ→ℂ := fun t => g t*Complex.exp (-(U:ℂ)*(t:ℂ)*I)
  have hh : Continuous h := by dsimp [h]; fun_prop
  have hhc : HasCompactSupport h := hc.mul_right
  have hi := compact_transform_integrable h hh hhc (z-1/2)
  have hic := compact_transform_integrable h hh hhc (conj z-1/2)
  have he (w : ℂ) : stripTransform h w = stripTransform g (w-(U:ℂ)*I) := by
    unfold stripTransform
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [h]
    rw [show (w-(U:ℂ)*I)*(t:ℂ) = -(U:ℂ)*(t:ℂ)*I+w*(t:ℂ) by ring,Complex.exp_add]
    ring
  rw [← he,← he]
  unfold mellinWindow stripTransform realShiftedTest
  have hic2 : Integrable (fun t : ℝ => conj (h t * Complex.exp ((conj z - 1/2)*(t:ℂ)))) :=
    hic.norm.mono
      (continuous_conj.comp (hh.mul (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simp [Complex.norm_conj])
  rw [← integral_conj,← integral_add hi hic2,← integral_div]
  apply integral_congr_ae
  filter_upwards [] with t
  change ((h t).re:ℂ)*Complex.exp ((z-1/2)*(t:ℂ)) =
    (h t*Complex.exp ((z-1/2)*(t:ℂ)) +
     conj (h t*Complex.exp ((conj z-1/2)*(t:ℂ))))/2
  have hexp : conj (Complex.exp ((conj z-1/2)*(t:ℂ))) =
      Complex.exp ((z-1/2)*(t:ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  rw [show conj (h t*Complex.exp ((conj z-1/2)*(t:ℂ))) =
      conj (h t)*Complex.exp ((z-1/2)*(t:ℂ)) by
        exact (map_mul _ _ _).trans (congrArg (fun x => conj (h t)*x) hexp)]
  rw [← add_mul,Complex.add_conj]
  push_cast
  ring

theorem realShiftedTest_positive (g : ℝ→ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (U : ℝ) (z : ℂ) (hz : 0 ≤ z.re ∧ z.re ≤ 1)
    (hp : ∀ w : ℂ, |w.re| ≤ 1/2 → 0 ≤ (stripTransform g w).re) :
    0 ≤ (mellinWindow (realShiftedTest g U) z).re := by
  rw [realShiftedTest_mellin g hg hc U z]
  have h1 := hp (z-1/2-(U:ℂ)*I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have h2 := hp (conj z-1/2-(U:ℂ)*I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  simp only [Complex.div_ofNat_re,Complex.add_re,conj_re]
  positivity
#print axioms realShiftedTest_isWindow
#print axioms realShiftedTest_mellin
#print axioms realShiftedTest_positive
end Nightfall.V21.Dedekind

```
## ActualProbeBounds
```lean
import ActualProbeSmooth
import ActualSincBound

noncomputable section
open Set MeasureTheory ComplexConjugate Filter
open scoped FourierTransform SchwartzMap
namespace Nightfall.V21.Native

theorem selfConv_center_L1_integrable (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ)) :
    Integrable (fun y : ℝ => ‖stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g) ((y:ℂ)*Complex.I)‖) := by
  let G := tiltSchwartz g hc (0:ℂ)
  have h : Integrable (fun ξ : ℝ => ‖𝓕 (G:ℝ→ℂ) ξ‖^2) := by
    change Integrable (fun ξ : ℝ => ‖(𝓕 G) ξ‖^2)
    exact ((𝓕 G).memLp 2 volume).integrable_norm_pow (by decide)
  have h' := h.comp_mul_left' (R := -(2*Real.pi)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (by positivity)))
  apply h'.congr
  filter_upwards [] with y
  rw [show ((y:ℂ)*Complex.I) = ((0:ℝ):ℂ)+(y:ℂ)*Complex.I by simp,
      stripTransform_convolution _ _ hc hc, stripTransform_tilt_fourier g hc 0 y, norm_mul,pow_two]
  have he : -(2*Real.pi)⁻¹ * y = -y/(2*Real.pi) := by ring
  rw [he]
  rfl

/-- Exact upper bound on a sinc-averaged compact central transform by its
    full L1 mass. It is uniform in the center frequency. -/
theorem sinc_center_bound (g : ℝ→ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hL : Integrable (fun y : ℝ => ‖stripTransform g ((y:ℂ)*Complex.I)‖))
    (V : ℝ) (hV : 0 < V) (y : ℝ) :
    ‖stripTransform (sincTest g V) ((y:ℂ)*Complex.I)‖ ≤
      (∫ u : ℝ, ‖stripTransform g ((u:ℂ)*Complex.I)‖)/(2*V) := by
  rw [sinc_stripTransform_average g hg hc V hV,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
  have he (u : ℝ) : (y:ℂ)*Complex.I+(u:ℂ)*Complex.I = ((y+u:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [he]
  have ht : Integrable (fun u : ℝ => ‖stripTransform g (((y+u:ℝ):ℂ)*Complex.I)‖) := by
    exact hL.comp_add_left y
  have hbound : (∫ u in Ioc (-V) V, ‖stripTransform g (((y+u:ℝ):ℂ)*Complex.I)‖) ≤
      ∫ u : ℝ, ‖stripTransform g ((u:ℂ)*Complex.I)‖ := by
    calc
      _ ≤ ∫ u : ℝ, ‖stripTransform g (((y+u:ℝ):ℂ)*Complex.I)‖ :=
        setIntegral_le_integral ht (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      _ = _ := integral_add_left_eq_self (fun u : ℝ => ‖stripTransform g ((u:ℂ)*Complex.I)‖) y
  have hh := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (-V) V))
    (fun u : ℝ => stripTransform g (((y+u:ℝ):ℂ)*Complex.I))).trans hbound
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem rieszFold_center_upper (g : ℝ→ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (D : ℝ) (hD : 0 ≤ D) (hp : ∀ y : ℝ, 0 ≤ (stripTransform g ((y:ℂ)*Complex.I)).re ∧
      (stripTransform g ((y:ℂ)*Complex.I)).re ≤ D) (qs : List (ℝ×ℝ)) (y : ℝ) :
    (stripTransform (rieszFold g qs) ((y:ℂ)*Complex.I)).re ≤ 2^qs.length * D := by
  induction qs with
  | nil => simpa [rieszFold] using (hp y).2
  | cons q qs ih =>
    change (stripTransform (rieszShift (rieszFold g qs) q.1 q.2) _).re ≤ _
    rw [rieszShift_transform _ (rieszFold_continuous _ hg _) (rieszFold_compact _ hc _),Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,List.length_cons,pow_succ]
    have hlo := rieszFold_center_positive g hg hc (fun y => (hp y).1) qs y
    have hcos : 1+Real.cos (y*q.1+q.2) ≤ 2 := by linarith [Real.cos_le_one (y*q.1+q.2)]
    calc
      _ ≤ 2*(2^qs.length*D) := mul_le_mul hcos ih hlo (by norm_num)
      _ = _ := by ring

theorem sincTest_hermitian (g : ℝ→ℂ) (hs : ∀ t, g (-t)=conj (g t)) (V t : ℝ) :
    sincTest g V (-t) = conj (sincTest g V t) := by
  unfold sincTest
  rw [hs,mul_neg,Real.sinc_neg,map_mul,Complex.conj_ofReal]

theorem sincTest_compact (g : ℝ→ℂ) (hc : HasCompactSupport g) (V : ℝ) :
    HasCompactSupport (sincTest g V) := hc.mul_right

/-- Transfer of both actual boundary inequalities to the full critical
    strip; unlike abstract Riesz_strip_bounds, no transform assumed. -/
theorem sechTest_re_bounds (g : ℝ→ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ∀ t, g (-t) = conj (g t)) (D : ℝ)
    (hp : ∀ y : ℝ, 0 ≤ (stripTransform g ((y:ℂ)*Complex.I)).re ∧
      (stripTransform g ((y:ℂ)*Complex.I)).re ≤ D)
    (w : ℂ) (hw : |w.re| ≤ 1/2) :
    0 ≤ (stripTransform (sechTest g) w).re ∧ (stripTransform (sechTest g) w).re ≤ D := by
  let H := sechTest g
  have hHc := sechTest_compact g hc
  have hHcon := sechTest_continuous g hg
  have hHsym := sechTest_hermitian g hs
  let Φ := stripTransform H
  have hΦ := compact_stripTransform_entire H hHcon hHc
  obtain ⟨B,hB⟩ := hHc.isCompact.isBounded.subset_closedBall (0:ℝ)
  let C := |B|+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsup (t : ℝ) (ht : H t ≠ 0) : |t| ≤ C := by
    have hh := hB (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, Real.dist_eq,sub_zero] at hh
    dsimp [C]; linarith [le_abs_self B]
  let M := Real.exp (C/2)*(∫ t : ℝ, ‖H t‖)
  have hbound (z : ℂ) (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1/2) (1/2)) : ‖Φ z‖ ≤ M := by
    change -1/2 ≤ z.re ∧ z.re ≤ 1/2 at hz
    exact compact_stripTransform_bound H hHcon hHc C hC hsup z
      (abs_le.mpr (by constructor <;> linarith [hz.1,hz.2]))
  have hb (y : ℝ) := sech_boundary_cancellation g H y (fun _ => rfl)
    hHsym (compact_transform_integrable H hHcon hHc _)
      (compact_transform_integrable H hHcon hHc _)
  have hleft (z : ℂ) (hz : z.re = -1/2) : 0 ≤ (Φ z).re ∧ (Φ z).re ≤ D := by
    have heq : z = ((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im] <;> norm_num
    rw [heq]
    rw [show (Φ (((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re = (stripTransform g ((z.im:ℂ)*Complex.I)).re from (hb z.im).2]
    exact hp z.im
  have hright (z : ℂ) (hz : z.re = 1/2) : 0 ≤ (Φ z).re ∧ (Φ z).re ≤ D := by
    have heq : z = ((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im] <;> norm_num
    rw [heq]
    change 0 ≤ (stripTransform H (((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re ∧
        (stripTransform H (((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re ≤ D
    rw [(hb z.im).1]
    exact hp z.im
  have hzone : w ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1/2) (1/2) := by
    change -1/2 ≤ w.re ∧ w.re ≤ 1/2
    constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
  constructor
  · exact strip_re_nonneg Φ (-1/2) (1/2) M (by norm_num)
      hΦ.diffContOnCl hbound (fun z hz => (hleft z hz).1) (fun z hz => (hright z hz).1) hzone
  · let F : ℂ→ℂ := fun z => (D:ℂ)-Φ z
    have hF : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip (-1/2) (1/2)) :=
      diffContOnCl_const.sub hΦ.diffContOnCl
    have hFB (z : ℂ) (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1/2) (1/2)) : ‖F z‖ ≤ |D|+M :=
      (norm_sub_le _ _).trans (add_le_add (by simp) (hbound z hz))
    have hl (z : ℂ) (hz : z.re = -1/2) : 0 ≤ (F z).re := by
      change 0 ≤ D-(Φ z).re
      exact sub_nonneg.mpr (hleft z hz).2
    have hr (z : ℂ) (hz : z.re = 1/2) : 0 ≤ (F z).re := by
      change 0 ≤ D-(Φ z).re
      exact sub_nonneg.mpr (hright z hz).2
    have h := strip_re_nonneg F (-1/2) (1/2) (|D|+M) (by norm_num) hF hFB hl hr hzone
    change 0 ≤ D-(Φ w).re at h
    exact sub_nonneg.mp h

def actualRieszProbe (g : 𝓢(ℝ,ℂ)) (V : ℝ) (qs : List (ℝ×ℝ)) : ℝ→ℂ :=
  sechTest (rieszFold (sincTest (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g) V) qs)

theorem actualRieszProbe_bounds (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (he : ∀ t, g (-t)=g t) (hr : ∀ t, (g t).im=0 ∧ 0 ≤ (g t).re)
    (V : ℝ) (hV : 0 < V) (qs : List (ℝ×ℝ)) (w : ℂ) (hw : |w.re|≤1/2) :
    0 ≤ (stripTransform (actualRieszProbe g V qs) w).re ∧
      (stripTransform (actualRieszProbe g V qs) w).re ≤
      2^qs.length*Real.pi*(∫ t : ℝ, ‖g t‖^2)/V := by
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
  have hfc : HasCompactSupport (f:ℝ→ℂ) := by
    obtain ⟨B,hB⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℝ)
    have hs (t : ℝ) (ht : g t ≠ 0) : |t| ≤ |B|+1 := by
      have h := hB (subset_tsupport _ ht)
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
      linarith [le_abs_self B]
    exact smoothPowers_compact g (|B|+1) (by positivity) hs 1
  have hfH (t : ℝ) : f (-t)=conj (f t) := by
    have hfe : f (-t) = f t := convolution_even g g he he t
    rw [hfe]
    have hi : (f t).im = 0 := (convolution_real_nonneg g g hc hr hr t).1
    apply Complex.ext <;> simp [hi]
  let S := sincTest f V
  have hSc := sincTest_compact f hfc V
  have hScont := (sincTest_smooth f (f.smooth _) V).continuous
  let E := ∫ t : ℝ, ‖g t‖^2
  have hE : 0 ≤ E := integral_nonneg fun t => sq_nonneg _
  have hL := selfConv_center_L1_integrable g hc
  have hLp : (∫ y : ℝ, ‖stripTransform f ((y:ℂ)*Complex.I)‖) = 2*Real.pi*E := by
    simpa [f,E,tiltSchwartz,tiltSchwartz_apply] using selfConv_strip_L1 g hc 0
  have hSbound (y : ℝ) : 0 ≤ (stripTransform S ((y:ℂ)*Complex.I)).re ∧
      (stripTransform S ((y:ℂ)*Complex.I)).re ≤ Real.pi*E/V := by
    refine ⟨sinc_center_positive f f.continuous hfc V hV y (selfConvolution_center_positive g hc he (fun t => (hr t).1)),?_⟩
    refine (Complex.re_le_norm _).trans ((sinc_center_bound f f.continuous hfc hL V hV y).trans_eq ?_)
    rw [hLp]; field_simp <;> ring
  have hh (y : ℝ) : 0 ≤ (stripTransform (rieszFold S qs) ((y:ℂ)*Complex.I)).re ∧
      (stripTransform (rieszFold S qs) ((y:ℂ)*Complex.I)).re ≤ 2^qs.length * (Real.pi*E/V) :=
    ⟨rieszFold_center_positive S hScont hSc (fun y => (hSbound y).1) qs y,
      rieszFold_center_upper S hScont hSc _ (by positivity) hSbound qs y⟩
  have h := sechTest_re_bounds (rieszFold S qs) (rieszFold_continuous S hScont qs)
    (rieszFold_compact S hSc qs) (rieszFold_hermitian S (sincTest_hermitian f hfH V) qs) _ hh w hw
  convert h using 1 <;> simp [actualRieszProbe,S,E,f] <;> ring
#print axioms selfConv_center_L1_integrable
#print axioms sinc_center_bound
#print axioms rieszFold_center_upper
#print axioms sechTest_re_bounds
#print axioms actualRieszProbe_bounds
end Nightfall.V21.Native

```
## StripTailBarrier
```lean
import AnalyticKernel
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Complex Set
open scoped Topology
namespace Nightfall.V21.Native

/-- Local rectangle bound on a harmonic real part. A small bound on the
    vertical sides in a neighborhood of radius d gives a value bound
    with an exponentially small leakage from the horizontal sides. -/
theorem local_strip_tail_barrier (Φ : ℂ→ℂ) (hΦ : Differentiable ℂ Φ)
    (D B y d : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) (hd : 0 < d)
    (hglobal : ∀ z : ℂ, |z.re|≤1/2 → (Φ z).re≤D)
    (hside : ∀ z : ℂ, (z.re = -1/2 ∨ z.re = 1/2) →
      |z.im-y|≤d → (Φ z).re≤B)
    (w : ℂ) (hw : |w.re|≤1/2) (hy : w.im=y) :
    (Φ w).re ≤ B + 2*D/(Real.cos (1/2)*Real.exp d) := by
  have hcos : 0 < Real.cos (1/2) := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_gt_three])
  let α := 2*D/(Real.cos (1/2)*Real.exp d)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let Ω : Set ℂ := Ioo (-1/2:ℝ) (1/2) ×ℂ Ioo (y-d) (y+d)
  let F : ℂ→ℂ := fun z => Complex.exp (Φ z-(B:ℂ)-(α:ℂ)*Complex.cos (z-(y:ℂ)*I))
  have hFd : Differentiable ℂ F := by
    unfold F
    fun_prop
  have hclosure : closure Ω = Icc (-1/2:ℝ) (1/2) ×ℂ Icc (y-d) (y+d) := by
    unfold Ω
    rw [closure_reProdIm,closure_Ioo (by norm_num),closure_Ioo (by linarith)]
  have hΩb : Bornology.IsBounded Ω := by unfold Ω; exact (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).reProdIm (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
  have hwc : w ∈ closure Ω := by
    rw [hclosure,mem_reProdIm]
    exact ⟨⟨by linarith [(abs_le.mp hw).1],(abs_le.mp hw).2⟩, ⟨by linarith,by linarith⟩⟩
  have hc (z : ℂ) (hz : |z.re| ≤ 1/2) : Real.cos (1/2) ≤ Real.cos z.re := by
    rw [← Real.cos_abs z.re]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hz
  have hbar (z : ℂ) : (Complex.cos (z-(y:ℂ)*I)).re = Real.cos z.re * Real.cosh (z.im-y) := by
    have h := cos_re_exact (2*(z-(y:ℂ)*I))
    rw [show 2*(z-(y:ℂ)*I)/2=z-(y:ℂ)*I by ring] at h
    simpa using h
  have hfront (z : ℂ) (hz : z∈frontier Ω) : ‖F z‖ ≤ 1 := by
    have hmem := frontier_subset_closure hz
    rw [hclosure,mem_reProdIm] at hmem
    have hzre : |z.re|≤1/2 := abs_le.mpr ⟨by linarith [hmem.1.1],hmem.1.2⟩
    have hzim : |z.im-y|≤d := abs_le.mpr ⟨by linarith [hmem.2.1],by linarith [hmem.2.2]⟩
    have hface : (z.re = -1/2 ∨ z.re = 1/2) ∨ (z.im = y-d ∨ z.im = y+d) := by
      unfold Ω at hz
      rw [frontier_reProdIm,closure_Ioo (show (-1/2:ℝ) ≠ 1/2 by norm_num),frontier_Ioo (show (-1/2:ℝ)<1/2 by norm_num),
        closure_Ioo (show y-d ≠ y+d by linarith),frontier_Ioo (show y-d<y+d by linarith)] at hz
      simp only [mem_union,mem_reProdIm,mem_insert_iff,mem_singleton_iff] at hz
      tauto
    have hbar0 : 0 ≤ (Complex.cos (z-(y:ℂ)*I)).re := by
      rw [hbar]; exact mul_nonneg (hcos.le.trans (hc z hzre)) (Real.cosh_pos _).le
    unfold F
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
    rcases hface with hv|hh
    · linarith [hside z hv hzim,mul_nonneg hα hbar0]
    · have hcosh : Real.cosh (z.im-y) = Real.cosh d := by
        rcases hh with hl|hr
        · rw [hl,show y-d-y = -d by ring,Real.cosh_neg]
        · rw [hr,show y+d-y=d by ring]
      have hlarge : D ≤ α*(Complex.cos (z-(y:ℂ)*I)).re := by
        rw [hbar,hcosh]
        have h1 : Real.exp d/2 ≤ Real.cosh d := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-d)]
        have h2 := mul_le_mul (hc z hzre) h1 (by positivity) (hcos.le.trans (hc z hzre))
        have h3 := mul_le_mul_of_nonneg_left h2 hα
        have heq : α*(Real.cos (1/2)*(Real.exp d/2)) = D := by
          dsimp [α]; field_simp <;> ring
        exact heq ▸ h3
      linarith [hglobal z hzre,hlarge,hB]
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hΩb hFd.diffContOnCl hfront hwc
  unfold F at hmax
  rw [Complex.norm_exp,Real.exp_le_one_iff] at hmax
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hmax
  have hsmall : (Complex.cos (w-(y:ℂ)*I)).re ≤ 1 := by rw [hbar,hy,sub_self,Real.cosh_zero,mul_one]; exact Real.cos_le_one _
  linarith [mul_le_of_le_one_right hα hsmall]

#print axioms local_strip_tail_barrier
end Nightfall.V21.Native

```
## ScaledProbeFamily
```lean
import ActualProbeBounds
import UniformTiltDecay
import StripTailBarrier

noncomputable section
open Set MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Nightfall.V21.Native

/-- Dilation of a single fixed smooth normalized seed. Defining it by
    composition avoids n-dependent uncontrolled derivative constants. -/
def dilatedSeed (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) : 𝓢(ℝ,ℂ) :=
  let H := Homeomorph.mulLeft₀ r hr.ne'
  ((hc.comp_homeomorph H).mul_left (f := fun _ : ℝ => (r:ℂ))).toSchwartzMap
    (contDiff_const.mul ((g.smooth _).comp (contDiff_const.mul contDiff_id)))

theorem dilatedSeed_apply (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    dilatedSeed g hc r hr t = (r:ℂ)*g (r*t) := rfl

theorem dilatedSeed_compact (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) : HasCompactSupport (dilatedSeed g hc r hr : ℝ→ℂ) := by
  have he : (dilatedSeed g hc r hr : ℝ→ℂ) = (fun _ : ℝ => (r:ℂ)) * ((g:ℝ→ℂ) ∘ Homeomorph.mulLeft₀ r hr.ne') := by funext t; rfl
  rw [he]
  exact (hc.comp_homeomorph (Homeomorph.mulLeft₀ r hr.ne')).mul_left

theorem dilatedSeed_support (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) (b : ℝ) (hs : ∀ t, g t ≠ 0 → |t| ≤ b)
    (t : ℝ) (ht : dilatedSeed g hc r hr t ≠ 0) : |t| ≤ b/r := by
  rw [dilatedSeed_apply] at ht
  have hh := hs (r*t) (right_ne_zero_of_mul ht)
  rw [abs_mul,abs_of_pos hr] at hh
  exact (le_div_iff₀ hr).mpr (by linarith [hh])

theorem dilatedSeed_mass (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) : (∫ t : ℝ, dilatedSeed g hc r hr t) = ∫ t : ℝ, g t := by
  simp_rw [dilatedSeed_apply]
  rw [integral_const_mul,Measure.integral_comp_mul_left (g:ℝ→ℂ) r]
  simp [abs_of_pos (inv_pos.mpr hr)]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

theorem dilatedSeed_transform (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) (w : ℂ) :
    stripTransform (dilatedSeed g hc r hr) w = stripTransform g (w/(r:ℂ)) := by
  unfold stripTransform
  simp_rw [dilatedSeed_apply,mul_assoc]
  rw [integral_const_mul]
  have he (t : ℝ) : g (r*t)*Complex.exp (w*(t:ℂ)) =
      (fun u : ℝ => g u*Complex.exp ((w/(r:ℂ))*(u:ℂ))) (r*t) := by
    push_cast
    congr 2
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun u : ℝ => g u*Complex.exp ((w/(r:ℂ))*(u:ℂ))) r]
  simp [abs_of_pos (inv_pos.mpr hr)]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

theorem dilatedSeed_even (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) (he : ∀ t, g (-t)=g t) (t : ℝ) :
    dilatedSeed g hc r hr (-t)=dilatedSeed g hc r hr t := by
  rw [dilatedSeed_apply,dilatedSeed_apply,mul_neg,he]
theorem dilatedSeed_real_nonneg (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (r : ℝ) (hr : 0 < r) (hg : ∀ t, (g t).im=0 ∧ 0≤(g t).re) (t : ℝ) :
    (dilatedSeed g hc r hr t).im=0 ∧ 0≤(dilatedSeed g hc r hr t).re := by
  rw [dilatedSeed_apply,Complex.mul_im,Complex.mul_re,(hg _).1]
  exact ⟨by simp, by simpa using mul_nonneg hr.le (hg (r*t)).2⟩

/-- n-fold dilated seed with fixed time support. Its central frequency
    tail is Gevrey-strength at H of order n, with a fixed seed constant. -/
theorem fixed_support_power_decay (g : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (g:ℝ→ℂ))
    (b : ℝ) (hb : 0 ≤ b) (hs : ∀ t, g t ≠ 0 → |t| ≤ b)
    (r : ℝ) (hr : 0 < r) (n : ℕ) (y : ℝ) (hy : y ≠ 0) :
    ‖stripTransform (smoothPowers (dilatedSeed g hc r hr) n) ((y:ℂ)*Complex.I)‖ ≤
      ((Real.exp (b/2)*((∫ t : ℝ, ‖deriv (g:ℝ→ℂ) t‖)+(1/2)*(∫ t : ℝ, ‖g t‖)) * r)/|y|)^(n+1) := by
  have hS := dilatedSeed_support g hc r hr b hs
  rw [smoothPowers_laplace _ (b/r) (by positivity) hS n,
      dilatedSeed_transform, norm_pow]
  have he : ((y:ℂ)*Complex.I)/(r:ℂ) = ((0:ℝ):ℂ)+((y/r:ℝ):ℂ)*Complex.I := by
    push_cast; simp; ring
  rw [he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := stripTransform_uniform_deriv_decay g hc b 0 (y/r) hs (by norm_num) (div_ne_zero hy hr.ne')
  rw [abs_div, abs_of_pos hr] at h
  exact h.trans_eq (by field_simp <;> ring)

#print axioms dilatedSeed_mass
#print axioms dilatedSeed_transform
#print axioms dilatedSeed_support
#print axioms fixed_support_power_decay
end Nightfall.V21.Native

```
## NativeGammaSignal
```lean
import NativeGeneralFieldFormula
import GammaRLogDerivative
import AnalyticKernel

noncomputable section
open NumberField Complex MeasureTheory Set
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.Assembly RH.FieldWeilLevels.GuinandWeil
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

def criticalPoint (y : ℝ) : ℂ := (1/2:ℂ)+(y:ℂ)*Complex.I

theorem central_mellin_mass (x : ℝ) (hx : 1 < x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    (∫ y : ℝ, mellinWindow g (criticalPoint y)) = (2*Real.pi:ℂ)*(g 0:ℂ) := by
  have h := mellinWindow_inversion x hx g hg (1/2) 0
  simp only [ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,Real.exp_zero,Complex.ofReal_one] at h
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold criticalPoint
  norm_num [Complex.ofReal_div] at h
  field_simp [hpi] at h ⊢
  convert h using 1
  congr 1
  funext y
  congr 1
  ring

theorem central_arch_integrable {a : ℝ} (ha : 0 ≤ a) (κ : ℝ)
    (x : ℝ) (hx : 1 < x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    Integrable (fun y : ℝ => mellinWindow g (criticalPoint y)*archFun a κ (criticalPoint y)) := by
  obtain ⟨C,hC,hdec⟩ := general_window_four_decay x hx g hg (1/2) (1/2)
  obtain ⟨D,hD,hgr⟩ := archFun_growth ha κ 1 le_rfl
  have hc : Continuous (fun y : ℝ => mellinWindow g (criticalPoint y)*archFun a κ (criticalPoint y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hz : 0 < (criticalPoint y).re := by simp [criticalPoint] <;> norm_num
    exact ((mellinWindow_differentiable x hx g hg (criticalPoint y)).mul (archFun_differentiableAt ha κ hz)).continuousAt.comp (by unfold criticalPoint; fun_prop)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2*C*D)) hc.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [norm_mul]
  have ht : 0 < 1+t^2 := by positivity
  have habs : 1+|t| ≤ 2*(1+t^2) := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
  have hstep := hdec (1/2) ⟨le_rfl,le_rfl⟩ t
  have hgrow := hgr (1/2) t le_rfl (by norm_num)
  have hstep' : ‖mellinWindow g (criticalPoint t)‖ ≤ C/(1+t^2)^2 := by simpa [criticalPoint,Complex.ofReal_div] using hstep
  have hgrow' : ‖archFun a κ (criticalPoint t)‖ ≤ D*(1+|t|) := by simpa [criticalPoint,Complex.ofReal_div] using hgrow
  calc
    _ ≤ C/(1+t^2)^2*(D*(1+|t|)) := mul_le_mul hstep' hgrow' (norm_nonneg _) (by positivity)
    _ ≤ 2*C*D/(1+t^2) := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) ht]
      have h := mul_le_mul_of_nonneg_left habs (show 0 ≤ C*D by positivity)
      have hh := mul_le_mul_of_nonneg_right h ht.le
      nlinarith only [hh]
    _ = _ := div_eq_mul_inv _ _

theorem central_arch_real {a : ℝ} (ha : 0 ≤ a) (κ : ℝ)
    (x : ℝ) (hx : 1 < x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    (∫ y : ℝ, mellinWindow g (criticalPoint y)*archFun a κ (criticalPoint y)).re =
      ∫ y : ℝ, cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y+a)).re) := by
  have hi := central_arch_integrable ha κ x hx g hg
  change RCLike.re (∫ y : ℝ, mellinWindow g (criticalPoint y)*archFun a κ (criticalPoint y)) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [show mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) by simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y]
  simp [archFun,Complex.mul_re]

/-- Equal field degrees cancel the common real Gamma-logderivative exactly.
    The remaining kernel is integrable and its coefficient is the
    signature difference. -/
theorem native_arch_equalDegree_point (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd : Module.finrank ℚ K = Module.finrank ℚ L) (y : ℝ) :
    nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re +
      nativeB K*(logDeriv Gammaℝ (criticalPoint y+1)).re -
    (nativeA L*(logDeriv Gammaℝ (criticalPoint y)).re +
      nativeB L*(logDeriv Gammaℝ (criticalPoint y+1)).re) =
      (nativeB K-nativeB L)*Real.pi/(2*Real.cosh (Real.pi*y)) := by
  have hK := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := InfinitePlace.card_add_two_mul_card_eq_rank L
  have hsum : nativeA K+nativeB K = nativeA L+nativeB L := by
    unfold nativeA nativeB
    push_cast
    exact_mod_cast (by omega : 2*(InfinitePlace.nrRealPlaces K+InfinitePlace.nrComplexPlaces K)+2*InfinitePlace.nrComplexPlaces K =
      2*(InfinitePlace.nrRealPlaces L+InfinitePlace.nrComplexPlaces L)+2*InfinitePlace.nrComplexPlaces L)
  have hγ := gammaR_shift_central_difference y
  rw [show (1/2:ℂ)+1+(y:ℂ)*Complex.I = criticalPoint y+1 by unfold criticalPoint; ring] at hγ
  change 2*((logDeriv Gammaℝ (criticalPoint y+1)).re-(logDeriv Gammaℝ (criticalPoint y)).re) = _ at hγ
  have hdiff :
      nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re+
        nativeB K*(logDeriv Gammaℝ (criticalPoint y+1)).re -
      (nativeA L*(logDeriv Gammaℝ (criticalPoint y)).re+
        nativeB L*(logDeriv Gammaℝ (criticalPoint y+1)).re) =
      (nativeB K-nativeB L)*((logDeriv Gammaℝ (criticalPoint y+1)).re -
        (logDeriv Gammaℝ (criticalPoint y)).re) := by
    linear_combination hsum * (logDeriv Gammaℝ (criticalPoint y)).re
  rw [hdiff]
  have hhalf : (logDeriv Gammaℝ (criticalPoint y+1)).re-(logDeriv Gammaℝ (criticalPoint y)).re =
      Real.pi/(2*Real.cosh (Real.pi*y)) := by
    calc
      _ = (2*((logDeriv Gammaℝ (criticalPoint y+1)).re-(logDeriv Gammaℝ (criticalPoint y)).re))/2 := by ring
      _ = _ := by rw [hγ]; ring
  rw [hhalf]
  ring

#print axioms central_mellin_mass
#print axioms central_arch_integrable
#print axioms central_arch_real
#print axioms native_arch_equalDegree_point
end Nightfall.V21.Dedekind

```
## PrimeMenuExact
```lean
import PrimeLogIsolation
import ActualProbeSmooth
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset Set ComplexConjugate MeasureTheory
open scoped BigOperators
namespace Nightfall.V21.Native

/-- An actual ternary choice of prime frequencies. -/
def primeChoice (i : Fin 3) : ℤ := (i.val:ℤ)-1
def primeFrequency (P : Finset Nat.Primes) (e : P→Fin 3) : ℝ :=
  ∑ p : P, (primeChoice (e p):ℝ)*Real.log ((p.val:Nat.Primes):ℕ)
def primeWeight (θ : ℝ) (i : Fin 3) : ℂ :=
  if i=1 then 1 else Complex.exp ((primeChoice i:ℂ)*(θ:ℂ)*Complex.I)/2
def menuWeight (P : Finset Nat.Primes) (θ : P→ℝ) (e : P→Fin 3) : ℂ :=
  ∏ p : P, primeWeight (θ p) (e p)

theorem primeChoice_bounds (i:Fin 3) : -1 ≤ primeChoice i ∧ primeChoice i ≤ 1 := by
  unfold primeChoice; omega

theorem primeFrequency_injective (P : Finset Nat.Primes) :
    Function.Injective (primeFrequency P) := by
  classical
  intro e f h
  let z (p:Nat.Primes) : ℤ := if hp:p∈P then primeChoice (e ⟨p,hp⟩)-primeChoice (f ⟨p,hp⟩) else 0
  have hsum : ∑ p ∈ P,(z p:ℝ)*Real.log (p:ℕ) = 0 := by
    rw [← Finset.sum_attach]
    have heq : (∑ p ∈ P.attach,(z p.val:ℝ)*Real.log ((p.val:Nat.Primes):ℕ)) =
        primeFrequency P e - primeFrequency P f := by
      unfold primeFrequency
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [show z p.val = primeChoice (e p)-primeChoice (f p) by simp [z,p.property]]
      push_cast
      ring
    rw [heq,h,sub_self]
  have hz := prime_log_integer_independent P z hsum
  funext p
  have hp := hz p p.property
  simp [z,p.property,primeChoice] at hp
  exact Fin.ext (by omega)

/-- A positive prime power can be a Riesz frequency only at the
    corresponding positive unit choice, and only for a menu prime. -/
theorem primeFrequency_primePower (P : Finset Nat.Primes) (e : P→Fin 3)
    (p : Nat.Primes) (k : ℕ) (hk : 0 < k)
    (h : primeFrequency P e = Real.log ((p:ℕ)^k:ℕ)) :
    ∃ hp : p∈P, k=1 ∧
      (∀ q : P, primeChoice (e q) = if q.val=p then 1 else 0) := by
  classical
  let a (q : Nat.Primes) : ℤ := if hq:q∈P then primeChoice (e ⟨q,hq⟩) else 0
  let z (q : Nat.Primes) : ℤ := a q - if q=p then (k:ℤ) else 0
  have ha : ∑ q∈P,(a q:ℝ)*Real.log (q:ℕ) = primeFrequency P e := by
    rw [← Finset.sum_attach]
    simp [a,primeFrequency]
  have hA : ∑ q∈insert p P,(a q:ℝ)*Real.log (q:ℕ) = primeFrequency P e := by
    by_cases hp : p∈P
    · simpa [Finset.insert_eq_of_mem hp] using ha
    · rw [Finset.sum_insert hp]
      simp [a,hp,ha]
  have hsingle : ∑ q∈insert p P, ((if q=p then (k:ℤ) else 0):ℝ)*Real.log (q:ℕ) =
      (k:ℝ)*Real.log (p:ℕ) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hne; simp [hne]
    · simp
  have hsum : ∑ q∈insert p P,(z q:ℝ)*Real.log (q:ℕ) = 0 := by
    simp only [z,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [hA,Finset.sum_eq_single p]
    · simp only [if_pos rfl,Int.cast_natCast]
      rw [h,Nat.cast_pow,Real.log_pow]
      simp <;> ring
    · intro q _ hne; simp [hne]
    · simp
  have hz := prime_log_integer_independent (insert p P) z hsum
  have hp0 := hz p (Finset.mem_insert_self p P)
  have hp : p∈P := by
    by_contra hp
    simp [z,a,hp] at hp0
    omega
  simp [z,a,hp] at hp0
  have hb := primeChoice_bounds (e ⟨p,hp⟩)
  have hk1 : k=1 := by omega
  refine ⟨hp,hk1,?_⟩
  intro q
  have hq := hz q (Finset.mem_insert_of_mem q.property)
  simp [z,a,q.property,hk1] at hq
  omega

/-- Finite exact isolation radius for all ternary frequencies. -/
theorem primeFrequency_isolation (P : Finset Nat.Primes) :
    ∃ δ > 0, ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e →
      δ ≤ |Real.log n-primeFrequency P e| := by
  classical
  obtain ⟨δ,hδ,h⟩ := finite_log_integer_isolation (Finset.univ : Finset (P→Fin 3)) (primeFrequency P)
  exact ⟨δ,hδ,fun e n hn hne => h e (Finset.mem_univ _) n hn hne⟩

#print axioms primeFrequency_injective
#print axioms primeFrequency_primePower
#print axioms primeFrequency_isolation
end Nightfall.V21.Native

namespace Nightfall.V21.Native
noncomputable section

def zeroChoice (P : Finset Nat.Primes) : P→Fin 3 := fun _ => 1
def unitChoice (P : Finset Nat.Primes) (p : P) : P→Fin 3 := fun q => if q=p then 2 else 1

theorem primeFrequency_zeroChoice (P : Finset Nat.Primes) :
    primeFrequency P (zeroChoice P) = 0 := by
  simp [primeFrequency,zeroChoice,primeChoice]

theorem menuWeight_zeroChoice (P : Finset Nat.Primes) (θ : P→ℝ) :
    menuWeight P θ (zeroChoice P) = 1 := by
  simp [menuWeight,zeroChoice,primeWeight]

theorem primeFrequency_unitChoice (P : Finset Nat.Primes) (p : P) :
    primeFrequency P (unitChoice P p) = Real.log ((p.val:Nat.Primes):ℕ) := by
  classical
  unfold primeFrequency
  rw [Finset.sum_eq_single p]
  · simp [unitChoice,primeChoice]
  · intro q _ hq; simp [unitChoice,primeChoice,hq]
  · simp

theorem menuWeight_unitChoice (P : Finset Nat.Primes) (θ : P→ℝ) (p : P) :
    menuWeight P θ (unitChoice P p) = Complex.exp ((θ p:ℂ)*Complex.I)/2 := by
  classical
  unfold menuWeight
  rw [Finset.prod_eq_single p]
  · simp [unitChoice,primeWeight,primeChoice]
  · intro q _ hq; simp [unitChoice,primeWeight,hq]
  · simp

def expandedMenu (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ) (t : ℝ) : ℂ :=
  ∑ e : P→Fin 3, menuWeight P θ e * g (t-primeFrequency P e)

/-- Each prime-power log that lies in the union of isolated compact
    translates is exactly a selected first-prime frequency. -/
theorem expandedMenu_zero_outside (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ)
    (δ : ℝ) (hs : ∀ t, δ ≤ |t| → g t=0)
    (hIso : ∀ (e : P→Fin 3) (n:ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|)
    (p : Nat.Primes) (k:ℕ) (hk:0<k) (hnot : ¬ (p∈P ∧ k=1)) :
    expandedMenu P θ g (Real.log ((p:ℕ)^k:ℕ)) = 0 := by
  classical
  unfold expandedMenu
  apply Finset.sum_eq_zero
  intro e he
  have hneq : Real.log ((p:ℕ)^k:ℕ) ≠ primeFrequency P e := by
    intro heq
    obtain ⟨hp,hk',_⟩ := primeFrequency_primePower P e p k hk heq.symm
    exact hnot ⟨hp,hk'⟩
  rw [hs _ (hIso e _ (pow_pos p.prop.pos _) hneq),mul_zero]

theorem expandedMenu_center (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ)
    (δ : ℝ) (hs : ∀ t, δ ≤ |t| → g t=0)
    (hIso : ∀ (e : P→Fin 3) (n:ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|) :
    expandedMenu P θ g 0 = g 0 := by
  classical
  unfold expandedMenu
  rw [Finset.sum_eq_single (zeroChoice P)]
  · rw [menuWeight_zeroChoice,primeFrequency_zeroChoice,sub_zero,one_mul]
  · intro e _ hne
    have hneq : Real.log (1:ℕ) ≠ primeFrequency P e := by
      intro h
      apply hne
      apply primeFrequency_injective P
      rw [primeFrequency_zeroChoice,← h]
      simp
    have hδ := hIso e 1 (by norm_num) hneq
    rw [Nat.cast_one,Real.log_one] at hδ
    rw [hs _ hδ,mul_zero]
  · simp

theorem expandedMenu_prime (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ) (p : P)
    (δ : ℝ) (hs : ∀ t, δ ≤ |t| → g t=0)
    (hIso : ∀ (e : P→Fin 3) (n:ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|) :
    expandedMenu P θ g (Real.log ((p.val:Nat.Primes):ℕ)) =
      (Complex.exp ((θ p:ℂ)*Complex.I)/2)*g 0 := by
  classical
  unfold expandedMenu
  rw [Finset.sum_eq_single (unitChoice P p)]
  · rw [menuWeight_unitChoice,primeFrequency_unitChoice,sub_self]
  · intro e _ hne
    have hneq : Real.log ((p.val:Nat.Primes):ℕ) ≠ primeFrequency P e := by
      intro h
      apply hne
      exact primeFrequency_injective P (h.symm.trans (primeFrequency_unitChoice P p).symm)
    rw [hs _ (hIso e _ p.val.prop.pos hneq),mul_zero]
  · simp

#print axioms expandedMenu_zero_outside
#print axioms expandedMenu_center
#print axioms expandedMenu_prime
end
end Nightfall.V21.Native

namespace Nightfall.V21.Native
noncomputable section

theorem expandedMenu_continuous (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ) (hg : Continuous g) :
    Continuous (expandedMenu P θ g) := by
  unfold expandedMenu
  exact continuous_finsetSum _ (fun e _ => continuous_const.mul (hg.comp (continuous_id.sub continuous_const)))

theorem expandedMenu_compact (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ) (hc : HasCompactSupport g) :
    HasCompactSupport (expandedMenu P θ g) := by
  unfold expandedMenu
  classical
  generalize (Finset.univ : Finset (P→Fin 3)) = S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0:ℝ→ℂ))
  | insert e S he ih =>
    simp only [Finset.sum_insert he]
    exact ((shift_compact g hc (primeFrequency P e)).mul_left).add ih

theorem expandedMenu_transform (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ)
    (hg : Continuous g) (hc : HasCompactSupport g) (y : ℝ) :
    stripTransform (expandedMenu P θ g) ((y:ℂ)*Complex.I) =
      (∏ p : P, (((1+Real.cos (y*Real.log ((p.val:Nat.Primes):ℕ)+θ p)):ℝ):ℂ)) *
        stripTransform g ((y:ℂ)*Complex.I) := by
  classical
  have hterm (e : P→Fin 3) :
      Integrable (fun t : ℝ => (menuWeight P θ e*g (t-primeFrequency P e)) *
        Complex.exp (((y:ℂ)*Complex.I)*(t:ℂ))) := by
    exact compact_transform_integrable _ (continuous_const.mul (hg.comp (continuous_id.sub continuous_const)))
      ((shift_compact g hc _).mul_left) _
  have hsum : stripTransform (expandedMenu P θ g) ((y:ℂ)*Complex.I) =
      ∑ e : P→Fin 3, stripTransform (fun t => menuWeight P θ e*g (t-primeFrequency P e)) ((y:ℂ)*Complex.I) := by
    unfold stripTransform expandedMenu
    simp_rw [Finset.sum_mul]
    rw [integral_finset_sum _ (fun e _ => hterm e)]
  rw [hsum]
  change (∑ e : P→Fin 3, stripTransform (fun t => menuWeight P θ e*g (t-primeFrequency P e)) ((y:ℂ)*Complex.I)) = _
  simp_rw [compact_transform_cmul,compact_transform_shift g hg hc, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have he (e : P→Fin 3) :
      Complex.exp (((y:ℂ)*Complex.I)*((primeFrequency P e:ℝ):ℂ)) =
      ∏ p : P, Complex.exp (((y:ℂ)*Complex.I)*((primeChoice (e p):ℂ)*(Real.log ((p.val:Nat.Primes):ℕ):ℂ))) := by
    unfold primeFrequency
    push_cast
    rw [Finset.mul_sum,Complex.exp_sum]
  simp_rw [he,menuWeight,← Finset.prod_mul_distrib]
  let F (p:P) (i:Fin 3) : ℂ := primeWeight (θ p) i * Complex.exp (((y:ℂ)*Complex.I)*((primeChoice i:ℂ)*(Real.log (p.val.val:ℝ):ℂ)))
  change (∑ e : P→Fin 3, ∏ p : P, F p (e p)) = _
  rw [← Fintype.prod_sum F]
  apply Finset.prod_congr rfl
  intro p _
  rw [Fin.sum_univ_three]
  dsimp [F]
  simp [primeWeight,primeChoice,Complex.cos]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Complex.exp_add,← Complex.exp_add]
  have hpos : (θ p:ℂ)*Complex.I+(y:ℂ)*Complex.I*Complex.log (p.val.val:ℂ) =
      ((y:ℂ)*Complex.log (p.val.val:ℂ)+(θ p:ℂ))*Complex.I := by ring
  have hneg : -((θ p:ℂ)*Complex.I)-((y:ℂ)*Complex.I*Complex.log (p.val.val:ℂ)) =
      (-(θ p:ℂ)+ -((y:ℂ)*Complex.log (p.val.val:ℂ)))*Complex.I := by ring
  rw [show -((θ p:ℂ)*Complex.I)+ -((y:ℂ)*Complex.I*Complex.log (p.val.val:ℂ)) =
      (-(θ p:ℂ)+ -((y:ℂ)*Complex.log (p.val.val:ℂ)))*Complex.I by ring,hpos]
  ring

theorem expandedMenu_hermitian (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ)
    (hs : ∀ t, g (-t)=conj (g t)) (t : ℝ) :
    expandedMenu P θ g (-t)=conj (expandedMenu P θ g t) := by
  classical
  let E : (P→Fin 3)≃(P→Fin 3) :=
    { toFun := fun e p => (e p).rev
      invFun := fun e p => (e p).rev
      left_inv := fun e => funext fun p => Fin.rev_rev (e p)
      right_inv := fun e => funext fun p => Fin.rev_rev (e p) }
  have hsig (i:Fin 3) : primeChoice i.rev = -primeChoice i := by
    fin_cases i <;> norm_num [primeChoice,Fin.rev]
  have hfreq (e:P→Fin 3) : primeFrequency P (E e) = -primeFrequency P e := by
    unfold primeFrequency
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    change (primeChoice (e p).rev:ℝ)*_ = -_
    rw [hsig,Int.cast_neg]
    ring
  have hw (e:P→Fin 3) : menuWeight P θ (E e) = conj (menuWeight P θ e) := by
    unfold menuWeight
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro p _
    change primeWeight (θ p) (e p).rev = conj (primeWeight (θ p) (e p))
    generalize e p = i
    fin_cases i <;> simp [primeWeight,primeChoice,Fin.rev,← Complex.exp_conj,Complex.conj_I, map_ofNat] <;> ring
  unfold expandedMenu
  rw [← Equiv.sum_comp E]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [hfreq,hw,show -t-(-primeFrequency P e)=-(t-primeFrequency P e) by ring,hs,map_mul]

#print axioms expandedMenu_transform
#print axioms expandedMenu_hermitian
end
end Nightfall.V21.Native

```
## ExactMenuProbe
```lean
import PrimeMenuExact
import ActualProbeBounds
import ScaledProbeFamily

noncomputable section
open Set MeasureTheory ComplexConjugate
open scoped BigOperators SchwartzMap
namespace Nightfall.V21.Native

def exactMenuProbe (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V : ℝ) : ℝ→ℂ :=
  sechTest (expandedMenu P θ (sincTest f V))

theorem exactMenuProbe_center (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|) :
    exactMenuProbe P θ f V 0 = f 0 := by
  unfold exactMenuProbe sechTest
  rw [expandedMenu_center P θ _ δ (fun t ht => by simp [sincTest,hs t ht]) hIso]
  simp [sincTest,Real.sinc_zero]

theorem exactMenuProbe_prime (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|)
    (p:P) :
    exactMenuProbe P θ f V (Real.log ((p.val:Nat.Primes):ℕ)) =
      Complex.exp ((θ p:ℂ)*Complex.I)* f 0 /
      (2*Complex.cosh ((1/2:ℝ)*(Real.log ((p.val:Nat.Primes):ℕ):ℂ))) := by
  unfold exactMenuProbe sechTest
  rw [expandedMenu_prime P θ _ p δ (fun t ht => by simp [sincTest,hs t ht]) hIso]
  simp [sincTest,Real.sinc_zero]
  ring

theorem exactMenuProbe_primePower_outside (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|)
    (p:Nat.Primes) (k:ℕ) (hk:0<k) (hnot : ¬ (p∈P ∧ k=1)) :
    exactMenuProbe P θ f V (Real.log ((p:ℕ)^k:ℕ)) = 0 := by
  unfold exactMenuProbe sechTest
  rw [expandedMenu_zero_outside P θ _ δ (fun t ht => by simp [sincTest,hs t ht]) hIso p k hk hnot,zero_div]

theorem expandedMenu_smooth (P : Finset Nat.Primes) (θ : P→ℝ) (g : ℝ→ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (expandedMenu P θ g) := by
  unfold expandedMenu
  exact ContDiff.sum (fun e _ => contDiff_const.mul (hg.comp (contDiff_id.sub contDiff_const)))

theorem exactMenuProbe_regular (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hH : ∀ t, f (-t)=conj (f t)) (V : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (exactMenuProbe P θ f V) ∧
    HasCompactSupport (exactMenuProbe P θ f V) ∧
    ∀ t, exactMenuProbe P θ f V (-t)=conj (exactMenuProbe P θ f V t) := by
  exact ⟨sechTest_smooth _ (expandedMenu_smooth P θ _ (sincTest_smooth f hf V)),
    sechTest_compact _ (expandedMenu_compact P θ _ (sincTest_compact f hc V)),
    sechTest_hermitian _ (expandedMenu_hermitian P θ _ (sincTest_hermitian f hH V))⟩

theorem exactMenuProbe_support (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ)
    (V δ R : ℝ) (hs : ∀ t, δ ≤ |t| → f t=0)
    (hR : ∀ e : P→Fin 3, |primeFrequency P e|+δ≤R) :
    ∀ t, exactMenuProbe P θ f V t ≠ 0 → |t| ≤ R := by
  intro t ht
  by_contra! h
  apply ht
  unfold exactMenuProbe sechTest expandedMenu
  have he : ∀ e : P→Fin 3, sincTest f V (t-primeFrequency P e)=0 := by
    intro e
    have h1 := abs_sub_abs_le_abs_sub t (primeFrequency P e)
    have hh : δ ≤ |t-primeFrequency P e| := by linarith [hR e]
    simp [sincTest,hs _ hh]
  simp [he]

/-- Real positivity and inverse-width leverage for the same expanded
    probe with exact support, not a separate Riesz construction. -/
theorem exactMenuProbe_bounds (P : Finset Nat.Primes) (θ : P→ℝ) (g : 𝓢(ℝ,ℂ))
    (hc : HasCompactSupport (g:ℝ→ℂ)) (he : ∀ t, g (-t)=g t)
    (hr : ∀ t, (g t).im=0 ∧ 0≤(g t).re)
    (V : ℝ) (hV : 0<V) (w:ℂ) (hw:|w.re|≤1/2) :
    let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
    0 ≤ (stripTransform (exactMenuProbe P θ f V) w).re ∧
      (stripTransform (exactMenuProbe P θ f V) w).re ≤ 2^P.card*Real.pi*(∫ t:ℝ, ‖g t‖^2)/V := by
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
  have hfc : HasCompactSupport (f:ℝ→ℂ) := by
    obtain ⟨B,hB⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℝ)
    have hs (t:ℝ) (ht:g t≠0) : |t|≤|B|+1 := by
      have h := hB (subset_tsupport _ ht)
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
      linarith [le_abs_self B]
    exact smoothPowers_compact g (|B|+1) (by positivity) hs 1
  have hfH (t:ℝ) : f (-t)=conj (f t) := by
    have hfe : f (-t)=f t := convolution_even g g he he t
    rw [hfe]
    have hi : (f t).im=0 := (convolution_real_nonneg g g hc hr hr t).1
    apply Complex.ext <;> simp [hi]
  let S := sincTest f V
  have hSc := sincTest_compact f hfc V
  have hScont := (sincTest_smooth f (f.smooth _) V).continuous
  let E := ∫ t:ℝ, ‖g t‖^2
  have hE : 0≤E := integral_nonneg fun t=>sq_nonneg _
  have hL := selfConv_center_L1_integrable g hc
  have hLp : (∫ y:ℝ, ‖stripTransform f ((y:ℂ)*Complex.I)‖)=2*Real.pi*E := by
    simpa [f,E,tiltSchwartz,tiltSchwartz_apply] using selfConv_strip_L1 g hc 0
  have hSbound (y:ℝ) : 0≤(stripTransform S ((y:ℂ)*Complex.I)).re ∧
    (stripTransform S ((y:ℂ)*Complex.I)).re ≤ Real.pi*E/V := by
    refine ⟨sinc_center_positive f f.continuous hfc V hV y (selfConvolution_center_positive g hc he (fun t => (hr t).1)),?_⟩
    refine (Complex.re_le_norm _).trans ((sinc_center_bound f f.continuous hfc hL V hV y).trans_eq ?_)
    rw [hLp]; field_simp <;> ring
  have hh (y:ℝ) : 0 ≤ (stripTransform (expandedMenu P θ S) ((y:ℂ)*Complex.I)).re ∧
    (stripTransform (expandedMenu P θ S) ((y:ℂ)*Complex.I)).re ≤ 2^P.card*(Real.pi*E/V) := by
    rw [expandedMenu_transform P θ S hScont hSc y,← Complex.ofReal_prod,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hprod0 : 0 ≤ (∏ p : P, (1+Real.cos (y*Real.log (p.val.val:ℝ)+θ p))) :=
      Finset.prod_nonneg (fun p _ => by linarith [Real.neg_one_le_cos (y*Real.log (p.val.val:ℝ)+θ p)])
    have hprod : (∏ p : P, (1+Real.cos (y*Real.log (p.val.val:ℝ)+θ p))) ≤ (2:ℝ)^P.card := by
      calc
        _ ≤ (∏ _ : P, (2:ℝ)) := Finset.prod_le_prod₀ (fun p _=>by linarith [Real.neg_one_le_cos (y*Real.log (p.val.val:ℝ)+θ p)]) (fun p _=>by linarith [Real.cos_le_one (y*Real.log (p.val.val:ℝ)+θ p)])
        _ = _ := by simp
    exact ⟨mul_nonneg hprod0 (hSbound y).1,mul_le_mul hprod (hSbound y).2 (hSbound y).1 (by positivity)⟩
  have h := sechTest_re_bounds (expandedMenu P θ S) (expandedMenu_continuous P θ S hScont)
    (expandedMenu_compact P θ S hSc) (expandedMenu_hermitian P θ S (sincTest_hermitian f hfH V)) _ hh w hw
  convert h using 1 <;> simp [exactMenuProbe,S,E,f] <;> ring

#print axioms exactMenuProbe_center
#print axioms exactMenuProbe_prime
#print axioms exactMenuProbe_primePower_outside
#print axioms exactMenuProbe_regular
#print axioms exactMenuProbe_support
#print axioms exactMenuProbe_bounds
end Nightfall.V21.Native

```
## NativeCombSignal
```lean
import NativeGammaSignal
import NativeEuler

noncomputable section
open NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
namespace Nightfall.V21.Dedekind

theorem nativeCoefficient_support (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : ¬ IsPrimePow n) : nativeCoefficient K n = 0 := by
  have h := nativeLogCoeff_support K n hn
  unfold nativeDedekindLogCoeff at h
  unfold nativeCoefficient mangoldt LSeries.logMul
  rw [← Complex.natCast_log]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h,mul_zero]

theorem nativeCoefficient_prime (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    nativeCoefficient K p = 2 * Real.log p * (ofNorm K p).card := by
  have h := nativeLogCoeff_prime_card K hp
  unfold nativeDedekindLogCoeff at h
  unfold nativeCoefficient mangoldt LSeries.logMul
  rw [← Complex.natCast_log]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h]
  ring

theorem generalPrimeComb_term (c : ℕ→ℝ) (g : ℝ→ℝ) (ε : ℝ)
    (n : ℕ) (hn : 0<n) :
    (c n:ℂ)*(n:ℂ)^(-(1+ε:ℂ)) *
      ((g (Real.log n):ℂ)*(Real.exp ((1/2+ε)*Real.log n):ℂ))
      = ((c n / Real.sqrt n * g (Real.log n):ℝ):ℂ) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hcp : (n:ℂ)^(-(1+ε:ℂ)) = (((n:ℝ)^(-(1+ε):ℝ):ℝ):ℂ) := by
    rw [show -(1+ε:ℂ)=((-(1+ε):ℝ):ℂ) by push_cast; ring,
      show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hn0.le]
  have he : Real.exp ((1/2+ε)*Real.log n) = (n:ℝ)^(1/2+ε:ℝ) := by
    rw [Real.rpow_def_of_pos hn0,mul_comm]
  have hm : (n:ℝ)^(-(1+ε):ℝ)*(n:ℝ)^(1/2+ε:ℝ) = 1/Real.sqrt n := by
    rw [← Real.rpow_add hn0,show -(1+ε)+(1/2+ε)=-(1/2:ℝ) by ring,
      Real.rpow_neg hn0.le,Real.sqrt_eq_rpow,one_div]; simp [one_div]
  rw [hcp,he]
  push_cast
  calc
    _ = (c n:ℂ)*(((n:ℝ)^(-(1+ε):ℝ):ℝ):ℂ)*(((n:ℝ)^(1/2+ε:ℝ):ℝ):ℂ)*(g (Real.log n):ℂ) := by ring
    _ = _ := by rw [mul_assoc (c n:ℂ),← Complex.ofReal_mul,hm]; push_cast; ring

theorem nativePrimeComb_finite (K : Type) [Field K] [NumberField K]
    (P : Finset ℕ) (g : ℝ→ℝ) (ε : ℝ)
    (hp : ∀ n∈P, Nat.Prime n)
    (hs : ∀ n, IsPrimePow n → n∉P → g (Real.log n)=0) :
    generalPrimeComb (nativeCoefficient K) g ε =
      ((∑ n∈P, 2*Real.log n*(ofNorm K n).card / Real.sqrt n * g (Real.log n):ℝ):ℂ) := by
  unfold generalPrimeComb
  rw [tsum_eq_sum (s:=P)]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [generalPrimeComb_term _ g ε n (hp n hn).pos,nativeCoefficient_prime K (hp n hn)]
  · intro n hn
    by_cases hpow : IsPrimePow n
    · simp [hs n hpow hn]
    · simp [nativeCoefficient_support K n hpow]

#print axioms nativeCoefficient_support
#print axioms nativeCoefficient_prime
#print axioms generalPrimeComb_term
#print axioms nativePrimeComb_finite
end Nightfall.V21.Dedekind

```
