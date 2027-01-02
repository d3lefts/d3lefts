# Native exact signed compact-probe formula and quantitative strip tails — 2027-01-02
Native Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and GLN 9924a353b78b2920c20fdf585ae0e302d6206451. All 18 audited endpoints in this batch (294 cumulative) compiled and were independently kernel-replayed with standard axioms only. Exit zero: ExactShiftedProbe, ExactProbeTail, NativeExactProbeSignal (covers NativeExactProbeComb and NativeArchContrast), NativeGammaBound, NativeShiftBounds. The exact signed native weighted zero formula now includes the actual finite-prime contrast, exact gamma difference and conductor, and canceled poles, not merely an abstract formula. The actual compact probe tail has a local strip barrier with explicit exponential leakage; gamma error is dominated by a finite integrable rational kernel. The remaining asymptotic summation, arbitrary unequal-zeta implication and general Artin/automorphic scope are not yet end-to-end certified. Third-party generic contour source: latticedefect/unified-field-lean, 682fce3d91954471fd53fe5ed27e881efff7a4ec, not redistributed here.

## ExactShiftedProbe
```lean
import ExactMenuProbe

noncomputable section
open Set MeasureTheory ComplexConjugate
open scoped BigOperators SchwartzMap
namespace Nightfall.V21.Native

theorem shiftedExact_center (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ U : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|) :
    realShiftedTest (exactMenuProbe P θ f V) U 0 = (f 0).re := by
  simp [realShiftedTest,exactMenuProbe_center P θ f V δ hs hIso]

theorem shiftedExact_prime (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ U : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|)
    (hf : (f 0).im=0) (p:P) :
    realShiftedTest (exactMenuProbe P θ f V) U (Real.log (p.val.val:ℝ)) =
      (f 0).re * Real.cos (θ p-U*Real.log (p.val.val:ℝ)) / (2*Real.cosh (Real.log (p.val.val:ℝ)/2)) := by
  unfold realShiftedTest
  rw [exactMenuProbe_prime P θ f V δ hs hIso p]
  have hreal : f 0 = ((f 0).re:ℂ) := by
    apply Complex.ext <;> simp [hf]
  have hcosh : Complex.cosh ((1/2:ℝ)*(Real.log (p.val.val:ℝ):ℂ)) =
      (Real.cosh (Real.log (p.val.val:ℝ)/2):ℂ) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_cosh]
    congr 2
    ring
  rw [hcosh,hreal]
  rw [div_mul_eq_mul_div]
  rw [show Complex.exp ((θ p:ℂ)*Complex.I) * ((f 0).re:ℂ) *
      Complex.exp (-(U:ℂ)*(Real.log (p.val.val:ℝ):ℂ)*Complex.I) =
      ((f 0).re:ℂ)*Complex.exp (((θ p-U*Real.log (p.val.val:ℝ):ℝ):ℂ)*Complex.I) by
    rw [mul_comm (Complex.exp _) _,mul_assoc,← Complex.exp_add]
    congr 1
    push_cast
    ring]
  rw [show (2:ℂ)*(Real.cosh (Real.log (p.val.val:ℝ)/2):ℂ) =
      ((2*Real.cosh (Real.log (p.val.val:ℝ)/2):ℝ):ℂ) by push_cast; rfl]
  rw [Complex.div_ofReal_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]

theorem shiftedExact_outside (P : Finset Nat.Primes) (θ : P→ℝ) (f : ℝ→ℂ) (V δ U : ℝ)
    (hs : ∀ t, δ ≤ |t| → f t=0)
    (hIso : ∀ (e : P→Fin 3) (n : ℕ), 0<n → Real.log n ≠ primeFrequency P e → δ ≤ |Real.log n-primeFrequency P e|)
    (p:Nat.Primes) (k:ℕ) (hk:0<k) (hnot : ¬(p∈P ∧ k=1)) :
    realShiftedTest (exactMenuProbe P θ f V) U (Real.log ((p:ℕ)^k:ℕ))=0 := by
  unfold realShiftedTest
  rw [exactMenuProbe_primePower_outside P θ f V δ hs hIso p k hk hnot]
  simp

theorem sech_prime_weight (p : ℕ) (hp : 0<p) :
    (Real.sqrt p)*(2*Real.cosh (Real.log (p:ℝ)/2)) = p+1 := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have h : Real.exp (Real.log (p:ℝ)/2)=Real.sqrt p := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp']
    congr 1
    ring
  rw [Real.cosh_eq,Real.exp_neg,h]
  have hne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp').ne'
  have hs := Real.sq_sqrt hp'.le
  field_simp [hne]
  nlinarith

#print axioms shiftedExact_center
#print axioms shiftedExact_prime
#print axioms shiftedExact_outside
#print axioms sech_prime_weight
end Nightfall.V21.Native

```
## ExactProbeTail
```lean
import ExactMenuProbe
import StripTailBarrier

noncomputable section
open Set MeasureTheory ComplexConjugate
open scoped BigOperators
namespace Nightfall.V21.Native

/-- Sinc averaging preserves a uniform bound over its entire frequency window. -/
theorem sinc_local_center_bound (f : ℝ→ℂ) (hf:Continuous f) (hc:HasCompactSupport f)
    (V:ℝ) (hV:0<V) (y B:ℝ) (hB:0≤B)
    (h : ∀ u:ℝ, |u|≤V → ‖stripTransform f (((y+u:ℝ):ℂ)*Complex.I)‖≤B) :
    ‖stripTransform (sincTest f V) ((y:ℂ)*Complex.I)‖≤B := by
  rw [sinc_stripTransform_average f hf hc V hV,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [intervalIntegral.integral_of_le (by linarith : -V≤V)]
  have he (u : ℝ) : (y:ℂ)*Complex.I+(u:ℂ)*Complex.I = ((y+u:ℝ):ℂ)*Complex.I := by push_cast; ring
  simp_rw [he]
  have hcont : Continuous (fun u:ℝ => ‖stripTransform f (((y+u:ℝ):ℂ)*Complex.I)‖) :=
    ((compact_stripTransform_entire f hf hc).continuous.comp (by fun_prop)).norm
  have hi := hcont.integrableOn_Icc (μ:=volume) (a:= -V) (b:=V)
  have hi' : IntegrableOn (fun u:ℝ => ‖stripTransform f (((y+u:ℝ):ℂ)*Complex.I)‖) (Ioc (-V) V) :=
    hi.mono_set Ioc_subset_Icc_self
  have hb : (∫ u in Ioc (-V) V, ‖stripTransform f (((y+u:ℝ):ℂ)*Complex.I)‖) ≤
      ∫ _ : ℝ in Ioc (-V) V, B := by
    refine setIntegral_mono_on hi' (?_) measurableSet_Ioc ?_
    · exact integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne
    · intro u hu
      exact h u (abs_le.mpr ⟨hu.1.le,hu.2⟩)
  have hconst : (∫ _ : ℝ in Ioc (-V) V, B) = 2*V*B := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤V-(-V))]
    simp [smul_eq_mul] <;> ring <;> simp
  rw [hconst] at hb
  have hh := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (-V) V))
    (fun u:ℝ => stripTransform f (((y+u:ℝ):ℂ)*Complex.I))).trans hb
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp <;> ring)

/-- A local tail bound for the actual compact prime-menu probe, promoted
    from the Fourier-axis neighborhood by the verified rectangle barrier. -/
theorem exactMenuProbe_local_tail (P : Finset Nat.Primes) (θ:P→ℝ) (f:ℝ→ℂ)
    (hf:Continuous f) (hc:HasCompactSupport f) (hs:∀ t,f (-t)=conj (f t))
    (V:ℝ) (hV:0<V) (D B y d:ℝ) (hD:0≤D) (hB:0≤B) (hd:0<d)
    (hglobal:∀ w:ℂ, |w.re|≤1/2 → (stripTransform (exactMenuProbe P θ f V) w).re≤D)
    (hdec:∀ u:ℝ, |u-y|≤d+V → ‖stripTransform f ((u:ℂ)*Complex.I)‖≤B)
    (w:ℂ) (hw:|w.re|≤1/2) (hy:w.im=y) :
    (stripTransform (exactMenuProbe P θ f V) w).re ≤
      2^P.card*B+2*D/(Real.cos (1/2)*Real.exp d) := by
  let S := sincTest f V
  let G := expandedMenu P θ S
  have hSc := sincTest_compact f hc V
  have hScont : Continuous S := by
    unfold S sincTest
    exact hf.mul (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  have hGc := expandedMenu_compact P θ S hSc
  have hGcont := expandedMenu_continuous P θ S hScont
  have hGH := expandedMenu_hermitian P θ S (sincTest_hermitian f hs V)
  let Φ := stripTransform (sechTest G)
  have hΦ := compact_stripTransform_entire _ (sechTest_continuous G hGcont) (sechTest_compact G hGc)
  have hbound (z:ℝ) (hz:|z-y|≤d) : (stripTransform G ((z:ℂ)*Complex.I)).re≤2^P.card*B := by
    have hS := sinc_local_center_bound f hf hc V hV z B hB (fun u hu => hdec (z+u) (by
      calc
        |z+u-y| = |(z-y)+u| := by congr 1; ring
        _ ≤ |z-y|+|u| := abs_add_le _ _
        _ ≤ d+V := add_le_add hz hu))
    rw [show G=expandedMenu P θ S by rfl,expandedMenu_transform P θ S hScont hSc z,
      ← Complex.ofReal_prod,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hp0 : 0≤ (∏ p:P,(1+Real.cos (z*Real.log (p.val.val:ℝ)+θ p))) :=
      Finset.prod_nonneg (fun p _=>by linarith [Real.neg_one_le_cos (z*Real.log (p.val.val:ℝ)+θ p)])
    have hp2 : (∏ p:P,(1+Real.cos (z*Real.log (p.val.val:ℝ)+θ p)))≤(2:ℝ)^P.card := by
      calc
        _ ≤ (∏ _ : P,(2:ℝ)) := Finset.prod_le_prod₀ (fun p _=>by linarith [Real.neg_one_le_cos (z*Real.log (p.val.val:ℝ)+θ p)]) (fun p _=>by linarith [Real.cos_le_one (z*Real.log (p.val.val:ℝ)+θ p)])
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hS) hp0).trans (mul_le_mul_of_nonneg_right hp2 hB)
  apply local_strip_tail_barrier Φ hΦ D (2^P.card*B) y d hD (by positivity) hd hglobal _ w hw hy
  intro z hz hz'
  have hb := sech_boundary_cancellation G (sechTest G) z.im (fun _=>rfl)
    (sechTest_hermitian G hGH)
    (compact_transform_integrable _ (sechTest_continuous G hGcont) (sechTest_compact G hGc) _)
    (compact_transform_integrable _ (sechTest_continuous G hGcont) (sechTest_compact G hGc) _)
  rcases hz with hneg|hpos
  · have he : z=((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hneg] <;> norm_num
    rw [he]
    change (stripTransform (sechTest G) (((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re≤_
    rw [hb.2]
    exact hbound z.im hz'
  · have he : z=((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hpos] <;> norm_num
    rw [he]
    change (stripTransform (sechTest G) (((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re≤_
    rw [hb.1]
    exact hbound z.im hz'

#print axioms sinc_local_center_bound
#print axioms exactMenuProbe_local_tail
end Nightfall.V21.Native

```
## NativeArchContrast
```lean
import NativeGammaSignal

noncomputable section
open NumberField Complex MeasureTheory
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.Assembly RH.FieldWeilLevels.GuinandWeil
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
namespace Nightfall.V21.Dedekind

def nativeArchIntegral (K : Type) [Field K] [NumberField K] (g : ℝ→ℝ) : ℂ :=
  (nativeA K:ℂ)*(∫ y : ℝ, mellinWindow g (criticalPoint y) *
      archFun 0 (Real.log (discr K).natAbs/nativeA K) (criticalPoint y)) +
  (nativeB K:ℂ)*(∫ y : ℝ, mellinWindow g (criticalPoint y) *
      archFun 1 0 (criticalPoint y))

theorem nativeA_pos (K : Type) [Field K] [NumberField K] : 0 < nativeA K := by
  unfold nativeA
  rw [← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  positivity

theorem central_cos_mass (x : ℝ) (hx : 1<x) (g:ℝ→ℝ) (hg:IsWindow x g) :
    (∫ y:ℝ, cosTransform g y) = 2*Real.pi*g 0 := by
  have h := central_mellin_mass x hx g hg
  have he : (fun y : ℝ => mellinWindow g (criticalPoint y)) =
      fun y => (cosTransform g y:ℂ) := by
    funext y
    simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y
  rw [he] at h
  have hb : (∫ y:ℝ, (cosTransform g y:ℂ)) = Complex.ofReal (∫ y:ℝ, cosTransform g y) := by
    exact integral_complex_ofReal (f:=cosTransform g)
  rw [hb] at h
  have hr := congrArg Complex.re h
  simpa [Complex.mul_re] using hr

theorem nativeArch_real (K : Type) [Field K] [NumberField K]
    (x : ℝ) (hx : 1<x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    (nativeArchIntegral K g).re =
      ∫ y:ℝ, cosTransform g y*(Real.log (discr K).natAbs +
        nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re +
        nativeB K*(logDeriv Gammaℝ (criticalPoint y+1)).re) := by
  let κ := Real.log (discr K).natAbs/nativeA K
  have ha := central_arch_integrable (show (0:ℝ)≤0 by norm_num) κ x hx g hg
  have hb := central_arch_integrable (show (0:ℝ)≤1 by norm_num) 0 x hx g hg
  have ha' : Integrable (fun y:ℝ => cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) := by
    apply ha.re.congr
    filter_upwards [] with y
    rw [show mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) by simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y]
    simp [archFun,Complex.mul_re]
  have hb' : Integrable (fun y:ℝ => cosTransform g y*(logDeriv Gammaℝ (criticalPoint y+1)).re) := by
    apply hb.re.congr
    filter_upwards [] with y
    rw [show mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) by simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y]
    simp [archFun,Complex.mul_re]
  unfold nativeArchIntegral
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [central_arch_real (by norm_num : (0:ℝ)≤0) κ x hx g hg,
      central_arch_real (by norm_num : (0:ℝ)≤1) 0 x hx g hg]
  simp only [Complex.ofReal_zero,add_zero,zero_add]
  rw [← integral_const_mul,← integral_const_mul]
  have hsum := integral_add (ha'.const_mul (nativeA K)) (hb'.const_mul (nativeB K))
  have hsum' :
      (∫ y:ℝ, nativeA K*(cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re))) +
      (∫ y:ℝ, nativeB K*(cosTransform g y*(logDeriv Gammaℝ (criticalPoint y+1)).re)) =
      ∫ y:ℝ, nativeA K*(cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) +
        nativeB K*(cosTransform g y*(logDeriv Gammaℝ (criticalPoint y+1)).re) := hsum.symm
  simp only [Complex.ofReal_one] 
  rw [hsum']
  apply integral_congr_ae
  filter_upwards [] with y
  have hκ : nativeA K*κ=Real.log (discr K).natAbs := by
    dsimp [κ]
    field_simp [(nativeA_pos K).ne']
  rw [show nativeA K*(cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) =
      cosTransform g y*(nativeA K*κ+nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re) by ring,hκ]
  ring

theorem nativeArch_integrable (K : Type) [Field K] [NumberField K]
    (x : ℝ) (hx : 1<x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    Integrable (fun y:ℝ => cosTransform g y*(Real.log (discr K).natAbs +
        nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re +
        nativeB K*(logDeriv Gammaℝ (criticalPoint y+1)).re)) := by
  let κ := Real.log (discr K).natAbs/nativeA K
  have ha := central_arch_integrable (show (0:ℝ)≤0 by norm_num) κ x hx g hg
  have hb := central_arch_integrable (show (0:ℝ)≤1 by norm_num) 0 x hx g hg
  have ha' : Integrable (fun y:ℝ => cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) := by
    apply ha.re.congr
    filter_upwards [] with y
    rw [show mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) by simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y]
    simp [archFun,Complex.mul_re]
  have hb' : Integrable (fun y:ℝ => cosTransform g y*(logDeriv Gammaℝ (criticalPoint y+1)).re) := by
    apply hb.re.congr
    filter_upwards [] with y
    rw [show mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) by simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y]
    simp [archFun,Complex.mul_re]
  apply ((ha'.const_mul (nativeA K)).add (hb'.const_mul (nativeB K))).congr
  filter_upwards [] with y
  have hκ : nativeA K*κ=Real.log (discr K).natAbs := by
    dsimp [κ]
    field_simp [(nativeA_pos K).ne']
  change nativeA K*(cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) +
    nativeB K*(cosTransform g y*(logDeriv Gammaℝ (criticalPoint y+1)).re) = _
  rw [show nativeA K*(cosTransform g y*(κ+(logDeriv Gammaℝ (criticalPoint y)).re)) =
      cosTransform g y*(nativeA K*κ+nativeA K*(logDeriv Gammaℝ (criticalPoint y)).re) by ring,hκ]
  ring

theorem nativeArch_contrast (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd:Module.finrank ℚ K = Module.finrank ℚ L)
    (x:ℝ) (hx:1<x) (g:ℝ→ℝ) (hg:IsWindow x g) :
    (nativeArchIntegral K g).re-(nativeArchIntegral L g).re =
      ∫ y:ℝ, cosTransform g y*(Real.log (discr K).natAbs-Real.log (discr L).natAbs+
      (nativeB K-nativeB L)*Real.pi/(2*Real.cosh (Real.pi*y))) := by
  rw [nativeArch_real K x hx g hg,nativeArch_real L x hx g hg]
  rw [← integral_sub (nativeArch_integrable K x hx g hg) (nativeArch_integrable L x hx g hg)]
  apply integral_congr_ae
  filter_upwards [] with y
  have h := native_arch_equalDegree_point K L hd y
  change cosTransform g y * _ - cosTransform g y * _ = _
  rw [← mul_sub]
  congr 1
  linarith only [h]

#print axioms nativeArch_integrable
#print axioms nativeArch_contrast
#print axioms nativeA_pos
#print axioms central_cos_mass
#print axioms nativeArch_real
end Nightfall.V21.Dedekind

```
## NativeExactProbeComb
```lean
import NativeCombSignal
import ExactShiftedProbe

noncomputable section
open NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.InputJoins.DedekindFE.Formula
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

/-- The actual native Euler term of the actual real shifted compact probe
    is the exact selected-prime menu; all infinitely many other prime-power
    terms vanish. No asymptotic approximation or conjectural trace. -/
theorem native_exact_probe_comb (K : Type) [Field K] [NumberField K]
    (P : Finset Nat.Primes) (θ:P→ℝ) (f:ℝ→ℂ) (V δ U ε:ℝ)
    (hs:∀ t,δ≤|t|→f t=0)
    (hIso:∀ (e:P→Fin 3) (n:ℕ),0<n→Real.log n≠primeFrequency P e→δ≤|Real.log n-primeFrequency P e|)
    (hf:(f 0).im=0) :
    (generalPrimeComb (nativeCoefficient K) (realShiftedTest (exactMenuProbe P θ f V) U) ε).re =
      ∑ p:P, 2*(f 0).re*Real.log (p.val.val:ℝ)*(ofNorm K p.val.val).card*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1) := by
  classical
  let Q := P.map ⟨fun p:Nat.Primes => p.val, Subtype.val_injective⟩
  have hQ (n:ℕ) (hn:n∈Q) : Nat.Prime n := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hn
    exact p.prop
  let G := realShiftedTest (exactMenuProbe P θ f V) U
  have hg (n:ℕ) (hn:IsPrimePow n) (hnot:n∉Q) : G (Real.log n)=0 := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    let p' : Nat.Primes := ⟨p,hp⟩
    have hn' : ¬(p'∈P ∧ k=1) := by
      intro h
      apply hnot
      rw [h.2,pow_one]
      exact Finset.mem_map.mpr ⟨p',h.1,rfl⟩
    exact shiftedExact_outside P θ f V δ U hs hIso p' k hk hn'
  rw [nativePrimeComb_finite K Q G ε hQ hg,Complex.ofReal_re]
  unfold Q
  rw [Finset.sum_map,← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p hp
  change 2*Real.log (p.val.val:ℝ)*(ofNorm K p.val.val).card/Real.sqrt p.val.val*
    G (Real.log (p.val.val:ℝ)) = _
  rw [show G (Real.log (p.val.val:ℝ)) = (f 0).re*Real.cos (θ p-U*Real.log (p.val.val:ℝ))/
      (2*Real.cosh (Real.log (p.val.val:ℝ)/2)) from shiftedExact_prime P θ f V δ U hs hIso hf p]
  rw [div_mul_div_comm,sech_prime_weight p.val.val p.val.prop.pos]
  ring

#print axioms native_exact_probe_comb
end Nightfall.V21.Dedekind

```
## NativeExactProbeSignal
```lean
import NativeArchContrast
import NativeExactProbeComb
import NativeProbeWindow

noncomputable section
open NumberField Complex ComplexConjugate MeasureTheory
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

def nativeWeightedZeros (ξ:ℂ→ℂ) (g:ℝ→ℝ) : ℝ :=
  (∑' ρ : XiZeros (normalizedNativeXi ξ),
    (xiDivisor (normalizedNativeXi ξ) ρ.val:ℂ)*mellinWindow g ρ.val).re

/-- Same compact Hermitian prime probe, actual native Dedekind zeros,
    literal exact selected Euler coefficients, and exact archimedean
    contrast for equal degrees. Pole terms cancel, without any RH premise. -/
theorem native_exact_probe_signal (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    (P:Finset Nat.Primes) (θ:P→ℝ) (f:ℝ→ℂ) (V δ U R:ℝ)
    (hR:0<R) (hR':∀ e:P→Fin 3, |primeFrequency P e|+δ≤R)
    (hf:ContDiff ℝ (⊤:ℕ∞) f) (hc:HasCompactSupport f) (hH:∀ t,f (-t)=conj (f t))
    (hs:∀ t,δ≤|t|→f t=0)
    (hIso:∀ (e:P→Fin 3) (n:ℕ),0<n→Real.log n≠primeFrequency P e→δ≤|Real.log n-primeFrequency P e|)
    (hf0:(f 0).im=0) :
    let g := realShiftedTest (exactMenuProbe P θ f V) U
    Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g) =
      (∫ y:ℝ, cosTransform g y*(Real.log (discr K).natAbs-Real.log (discr L).natAbs+
        (nativeB K-nativeB L)*Real.pi/(2*Real.cosh (Real.pi*y)))) -
      4*Real.pi*(f 0).re*(∑ p:P, Real.log (p.val.val:ℝ)*
        ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)) := by
  let h := exactMenuProbe P θ f V
  let g := realShiftedTest h U
  let x := Real.exp (2*R)
  have hx : 1<x := Real.one_lt_exp_iff.mpr (by linarith)
  have hh := exactMenuProbe_regular P θ f hf hc hH V
  have hg : IsWindow x g := realShiftedTest_isWindow h hh.1 hh.2.2 R U hR
    (exactMenuProbe_support P θ f V δ R hs hR')
  have hK := native_general_dedekind_formula K ξK hξK x hx g hg 1 (by norm_num)
  have hL := native_general_dedekind_formula L ξL hξL x hx g hg 1 (by norm_num)
  have hcpoint (y:ℝ) : criticalPoint y = (((1/2:ℝ):ℂ)+(y:ℂ)*I) := by
    unfold criticalPoint
    push_cast
    ring
  have harch (M:Type) [Field M] [NumberField M] :
      nativeArchIntegral M g =
      (nativeA M:ℂ)*(∫ y:ℝ, mellinWindow g (((1/2:ℝ):ℂ)+(y:ℂ)*I)*
        archFun 0 (Real.log (discr M).natAbs/nativeA M) (((1/2:ℝ):ℂ)+(y:ℂ)*I))+
      (nativeB M:ℂ)*(∫ y:ℝ, mellinWindow g (((1/2:ℝ):ℂ)+(y:ℂ)*I)*
        archFun 1 0 (((1/2:ℝ):ℂ)+(y:ℂ)*I)) := by
    unfold nativeArchIntegral
    simp_rw [hcpoint]
  have hKr := congrArg Complex.re hK
  have hLr := congrArg Complex.re hL
  rw [add_assoc,← harch K] at hKr
  change ((Real.pi:ℂ)*_).re =
    (4*(Real.pi:ℂ)*(poleMoment g:ℂ)+nativeArchIntegral K g-2*(Real.pi:ℂ)*generalPrimeComb (nativeCoefficient K) g 1).re at hKr
  rw [add_assoc,← harch L] at hLr
  change ((Real.pi:ℂ)*_).re =
    (4*(Real.pi:ℂ)*(poleMoment g:ℂ)+nativeArchIntegral L g-2*(Real.pi:ℂ)*generalPrimeComb (nativeCoefficient L) g 1).re at hLr
  simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at hKr hLr
  norm_num [Complex.mul_im] at hKr hLr
  change Real.pi*nativeWeightedZeros ξK g = _ at hKr
  change Real.pi*nativeWeightedZeros ξL g = _ at hLr
  have hk := native_exact_probe_comb K P θ f V δ U 1 hs hIso hf0
  have hl := native_exact_probe_comb L P θ f V δ U 1 hs hIso hf0
  change (generalPrimeComb (nativeCoefficient K) g 1).re = _ at hk
  change (generalPrimeComb (nativeCoefficient L) g 1).re = _ at hl
  have ha := nativeArch_contrast K L hd x hx g hg
  dsimp only
  change Real.pi*(nativeWeightedZeros ξK g-nativeWeightedZeros ξL g) = _
  have hmenu : (∑ p:P, 2*(f 0).re*Real.log (p.val.val:ℝ)*(ofNorm K p.val.val).card*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)) -
      (∑ p:P, 2*(f 0).re*Real.log (p.val.val:ℝ)*(ofNorm L p.val.val).card*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)) =
      2*(f 0).re*(∑ p:P, Real.log (p.val.val:ℝ)*
        ((ofNorm K p.val.val).card-(ofNorm L p.val.val).card:ℝ)*
        Real.cos (θ p-U*Real.log (p.val.val:ℝ))/(p.val.val+1)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  calc
    _ = (nativeArchIntegral K g).re-(nativeArchIntegral L g).re -
        2*Real.pi*((generalPrimeComb (nativeCoefficient K) g 1).re-(generalPrimeComb (nativeCoefficient L) g 1).re) := by
      linarith only [hKr,hLr]
    _ = _ := by rw [ha,hk,hl,hmenu]; ring

#print axioms native_exact_probe_signal
end Nightfall.V21.Dedekind

```
## NativeGammaBound
```lean
import NativeArchContrast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
open NumberField Complex MeasureTheory
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.Assembly RH.FieldWeilLevels.GuinandWeil
open RH.FieldWeilLevels.Formula RH.InputJoins.DedekindFE.Formula
namespace Nightfall.V21.Dedekind

theorem cosh_pi_ge_one_add_sq (y:ℝ) : 1+y^2 ≤ Real.cosh (Real.pi*y) := by
  let t := Real.pi*|y|/2
  have ht : 0≤t := by dsimp [t]; positivity
  have h := Real.self_le_sinh_iff.mpr ht
  have hh : t^2≤Real.sinh t^2 := by exact pow_le_pow_left₀ ht h 2
  have he : Real.cosh (Real.pi*y)=Real.cosh (2*t) := by
    rw [show 2*t=Real.pi*|y| by dsimp [t]; ring,← abs_of_pos Real.pi_pos,← abs_mul,Real.cosh_abs]
    rw [abs_of_pos Real.pi_pos]
  rw [he,Real.cosh_two_mul,Real.cosh_sq]
  have hπ : 1≤Real.pi/2 := by linarith [Real.pi_gt_three]
  have h1 : |y|≤t := by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (abs_nonneg y)]
  have h2 : y^2≤t^2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) h1 2
  nlinarith [sq_nonneg (Real.sinh t)]

theorem central_cos_integrable (x:ℝ) (hx:1<x) (g:ℝ→ℝ) (hg:IsWindow x g) :
    Integrable (cosTransform g) := by
  obtain ⟨C,hC,h⟩ := general_window_four_decay x hx g hg (1/2) (1/2)
  have he (y:ℝ) : mellinWindow g (criticalPoint y) = (cosTransform g y:ℂ) := by
    simpa [criticalPoint,Complex.ofReal_div] using mellinWindow_critical x g hg y
  have hc : Continuous (cosTransform g) := by
    have h1 : Continuous (fun y:ℝ => (mellinWindow g (criticalPoint y)).re) :=
      Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr (fun z => (mellinWindow_differentiable x hx g hg z).continuousAt)).comp (by unfold criticalPoint; fun_prop))
    convert h1 using 1
    funext y
    rw [he]
    simp
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C) hc.aestronglyMeasurable ?_
  filter_upwards [] with y
  have hh := h (1/2) ⟨le_rfl,le_rfl⟩ y
  have h' : ‖cosTransform g y‖≤C/(1+y^2)^2 := by
    rw [← Complex.norm_real,←he]
    simpa [criticalPoint,Complex.ofReal_div] using hh
  refine h'.trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC (by positivity) (by nlinarith [sq_nonneg (y^2)])

theorem gamma_error_bound (D b:ℝ) (g:ℝ→ℝ) (hD:0≤D)
    (hg:Continuous (cosTransform g)) (h:∀ y,0≤cosTransform g y ∧ cosTransform g y≤D) :
    let C := ∫ y:ℝ,(1+y^2)⁻¹
    |∫ y:ℝ,cosTransform g y*b*Real.pi/(2*Real.cosh (Real.pi*y))|≤
      D * |b| * Real.pi/2*C := by
  let F := fun y:ℝ => cosTransform g y*b*Real.pi/(2*Real.cosh (Real.pi*y))
  let c := D * |b| * Real.pi/2
  have hc : 0≤c := by dsimp [c]; positivity
  have hcont : Continuous F := by
    unfold F
    exact ((hg.mul continuous_const).mul continuous_const).div (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))) (fun y=>by positivity)
  have hp (y:ℝ) : ‖F y‖≤c*(1+y^2)⁻¹ := by
    dsimp [F,c]
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (h y).1,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0<2*Real.cosh (Real.pi*y))]
    calc
      _ ≤ D * |b| * Real.pi/(2*Real.cosh (Real.pi*y)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h y).2 (abs_nonneg b)) Real.pi_pos.le) (by positivity)
      _ ≤ D * |b| * Real.pi/(2*(1+y^2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (cosh_pi_ge_one_add_sq y) (by norm_num))
      _ = _ := by field_simp <;> ring
  have hi := Integrable.mono' (integrable_inv_one_add_sq.const_mul c) hcont.aestronglyMeasurable (Filter.Eventually.of_forall hp)
  have hh := integral_mono_ae hi.norm (integrable_inv_one_add_sq.const_mul c) (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at hh
  exact (norm_integral_le_integral_norm F).trans hh

#print axioms cosh_pi_ge_one_add_sq
#print axioms central_cos_integrable
#print axioms gamma_error_bound
end Nightfall.V21.Dedekind

```
## NativeShiftBounds
```lean
import NativeProbeWindow
import ExactProbeTail

noncomputable section
open Set MeasureTheory Complex ComplexConjugate
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

theorem realShiftedTest_upper (g:ℝ→ℂ) (hg:Continuous g) (hc:HasCompactSupport g)
    (U D:ℝ) (z:ℂ) (hz:0≤z.re ∧ z.re≤1)
    (hp:∀ w:ℂ, |w.re|≤1/2 → (stripTransform g w).re≤D) :
    (mellinWindow (realShiftedTest g U) z).re≤D := by
  rw [realShiftedTest_mellin g hg hc U z]
  have h1 := hp (z-1/2-(U:ℂ)*Complex.I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have h2 := hp (conj z-1/2-(U:ℂ)*Complex.I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  simp only [Complex.div_ofNat_re,Complex.add_re,conj_re]
  linarith

theorem realShiftedTest_pair_tail (g:ℝ→ℂ) (hg:Continuous g) (hc:HasCompactSupport g)
    (U:ℝ) (z:ℂ) (hz:0≤z.re ∧ z.re≤1)
    (B:ℝ→ℝ) (hp:∀ w:ℂ, |w.re|≤1/2 → (stripTransform g w).re≤B w.im) :
    (mellinWindow (realShiftedTest g U) z).re≤(B (z.im-U)+ B (-z.im-U))/2 := by
  rw [realShiftedTest_mellin g hg hc U z]
  have h1 := hp (z-1/2-(U:ℂ)*Complex.I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have h2 := hp (conj z-1/2-(U:ℂ)*Complex.I) (by simp; exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  simp only [Complex.div_ofNat_re,Complex.add_re,conj_re]
  simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,conj_im] at h1 h2
  linarith

#print axioms realShiftedTest_upper
#print axioms realShiftedTest_pair_tail
end Nightfall.V21.Dedekind

```
