# Fixed support, uniform energy, conjugate divisors and local spectral counts
Native Lean 4.34.1; pinned Mathlib and GLN as in preceding certificate. All 6 new audited endpoints build and independently kernel-replay with standard axioms (300 cumulative). Leaf exit zero: ProbeEnergy, NativeZeroConj, ConcreteFixedProbeFamily, NativeCountInterval. These are the actual normalized compact filter family, exact ordinary native zero divisor symmetry, and literal arbitrary integer-radius native zero count. The final dyadic sum and general original v21 endpoints remain open in formalization.

## ProbeEnergy
```lean
import ExactShiftedProbe
import ExactProbeTail

noncomputable section
open Set MeasureTheory
open scoped SchwartzMap
namespace Nightfall.V21.Native

/-- Exact mass normalization and fixed support force a uniform positive
    L2 normalization, independently of smoothing order. -/
theorem compact_unit_mass_energy (g : 𝓢(ℝ,ℂ))
    (R:ℝ) (hR:0<R) (hs:∀ t, g t≠0 → |t|≤R)
    (hm:(∫ t:ℝ,g t)=1) :
    1 ≤ 2*R*(∫ t:ℝ, ‖g t‖^2) := by
  let S := Icc (-R) R
  let c := 1/(2*R)
  have hc : 0<c := by dsimp [c]; positivity
  have hi : Integrable (fun t:ℝ => (g t).re) := g.integrable.re
  have hE : Integrable (fun t:ℝ => ‖g t‖^2) := (g.memLp 2 volume).integrable_norm_pow (by decide)
  have hmre : (∫ t:ℝ,(g t).re)=1 := by
    have h := congrArg Complex.re hm
    change RCLike.re (∫ t:ℝ,g t) = 1 at h
    rwa [← integral_re g.integrable] at h
  have hS : (∫ t in S,(g t).re)=1 := by
    rw [← hmre]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : g t=0 := by
      by_contra hn
      apply ht
      exact abs_le.mp (hs t hn)
    simp [hz]
  have hin : IntegrableOn (fun t:ℝ => c^2) S := integrableOn_const (by unfold S; exact measure_Icc_lt_top.ne)
  have hconst : (∫ _ in S,c^2) = 2*R*c^2 := by
    unfold S
    rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤R-(-R))]
    simp [smul_eq_mul] <;> ring <;> simp
  have hineq : (∫ t in S,2*c*(g t).re) ≤ ∫ t in S, ‖g t‖^2+c^2 := by
    refine setIntegral_mono_on ((hi.const_mul _).integrableOn) (hE.integrableOn.add hin) measurableSet_Icc ?_
    intro t ht
    have hnorm := Complex.abs_re_le_norm (g t)
    have hnorm2 : (g t).re^2≤‖g t‖^2 := by
      rw [← sq_abs (g t).re]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    nlinarith [sq_nonneg ((g t).re-c)]
  rw [integral_const_mul,hS,mul_one,integral_add hE.integrableOn hin,hconst] at hineq
  have hEbound := setIntegral_le_integral (s:=S) hE (Filter.Eventually.of_forall fun t => sq_nonneg ‖g t‖)
  have h : 2*c ≤ (∫ t:ℝ,‖g t‖^2)+2*R*c^2 := hineq.trans (add_le_add hEbound le_rfl)
  dsimp [c] at h
  field_simp [hR.ne'] at h
  nlinarith

#print axioms compact_unit_mass_energy
end Nightfall.V21.Native

```
## NativeZeroConj
```lean
import NativeNormalizedDivisor
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open NumberField Complex ComplexConjugate Set
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
namespace Nightfall.V21.Dedekind

theorem iteratedDeriv_conj_symm (f:ℂ→ℂ) (hf:∀ z,f (conj z)=conj (f z)) (n:ℕ) :
    ∀ z, iteratedDeriv n f (conj z)=conj (iteratedDeriv n f z) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let g := iteratedDeriv n f
    have he : conj ∘ g ∘ conj = g := by
      funext z
      change conj (g (conj z))=g z
      dsimp [g]
      rw [ih,Complex.conj_conj]
    have hd : deriv g = conj ∘ deriv g ∘ conj := by
      conv_lhs => rw [←he]
      rw [deriv_conj_conj]
    intro z
    have h := congrArg (fun h:ℂ→ℂ => h (conj z)) hd
    simpa [iteratedDeriv_succ,g,Function.comp_apply] using h

theorem analyticOrder_conj_symm (f:ℂ→ℂ) (hf:∀ z,AnalyticAt ℂ f z)
    (hs:∀ z,f (conj z)=conj (f z)) (z:ℂ) :
    analyticOrderAt f (conj z)=analyticOrderAt f z := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf (conj z)),
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z)]
  constructor <;> intro h i hi
  · have hh := h i hi
    rw [iteratedDeriv_conj_symm f hs i] at hh
    have hhh := congrArg conj hh
    simpa using hhh
  · rw [iteratedDeriv_conj_symm f hs i,h i hi,map_zero]

theorem normalizedNativeXi_divisor_conj (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) (z:ℂ) :
    xiDivisor (normalizedNativeXi ξ) (conj z)=xiDivisor (normalizedNativeXi ξ) z := by
  unfold xiDivisor
  rw [normalizedNativeXi_divisor K ξ hξ]
  simp only [Function.locallyFinsuppWithin.coe_nsmul,Pi.smul_apply]
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hξ.entire
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (mem_univ (conj z)),
      MeromorphicOn.AnalyticOnNhd.divisor_apply ha (mem_univ z),
      analyticOrder_conj_symm ξ (fun z=>ha z (mem_univ z)) (native_xi_conj K ξ hξ) z]

#print axioms iteratedDeriv_conj_symm
#print axioms analyticOrder_conj_symm
#print axioms normalizedNativeXi_divisor_conj
end Nightfall.V21.Dedekind

```
## ConcreteFixedProbeFamily
```lean
import ProbeEnergy

noncomputable section
open Set MeasureTheory
open scoped SchwartzMap
namespace Nightfall.V21.Native

/-- One fixed seed, dilated then convolved, supplies the actual
    order-dependent compact probe, with uniform lower energy and
    exponential-in-order central frequency decay. -/
theorem fixed_probe_family (δ:ℝ) (hδ:0<δ) :
    ∃ C>0, ∀ n:ℕ, ∃ g:𝓢(ℝ,ℂ),
      HasCompactSupport (g:ℝ→ℂ) ∧ (∫ t:ℝ,g t)=1 ∧
      (∀ t,g (-t)=g t) ∧ (∀ t,(g t).im=0 ∧ 0≤(g t).re) ∧
      (∀ t,g t≠0→|t|≤δ/4) ∧
      1≤δ/2*(∫ t:ℝ,‖g t‖^2) ∧
      (∀ y:ℝ,y≠0→‖stripTransform
        (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g)
        ((y:ℂ)*Complex.I)‖≤(C*(n+1:ℕ)/|y|)^(2*(n+1))) := by
  let G := seedSchwartz 1 (by norm_num)
  let A := Real.exp (1/2)*((∫ t:ℝ,‖deriv (G:ℝ→ℂ) t‖)+(1/2)*(∫ t:ℝ,‖G t‖))
  have hA : 0≤A := by dsimp [A]; positivity
  let C := 4*(A+1)/δ
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n
  let r := 4*(n+1:ℕ)/δ
  have hr : 0<r := by dsimp [r]; positivity
  have hgc := seed_compact 1 (by norm_num)
  let d := dilatedSeed G hgc r hr
  let g := smoothPowers d n
  have hd : HasCompactSupport (d:ℝ→ℂ) := dilatedSeed_compact G hgc r hr
  have hds := dilatedSeed_support G hgc r hr 1 (seed_support 1 (by norm_num))
  have hgs (t:ℝ) (ht:g t≠0) : |t|≤δ/4 := by
    have h := smoothPowers_support d (1/r) hds n t ht
    have he : ((n:ℝ)+1)*(1/r)=δ/4 := by
      dsimp [r]; push_cast; field_simp <;> ring
    exact he ▸ h
  have hgc' : HasCompactSupport (g:ℝ→ℂ) := smoothPowers_compact d (1/r) (by positivity) hds n
  have hm : (∫ t:ℝ,g t)=1 := smoothPowers_mass d (by rw [dilatedSeed_mass,seed_mass]) n
  have he := smoothPowers_even d (dilatedSeed_even G hgc r hr (seed_even 1 (by norm_num))) n
  have hreal := smoothPowers_real_nonneg d hd (dilatedSeed_real_nonneg G hgc r hr (seed_real_nonneg 1 (by norm_num))) n
  refine ⟨g,hgc',hm,he,hreal,hgs,?_,?_⟩
  · have hh := compact_unit_mass_energy g (δ/4) (by positivity) hgs hm
    linarith only [hh]
  · intro y hy
    have hh := fixed_support_power_decay G hgc 1 (by norm_num) (seed_support 1 (by norm_num)) r hr n y hy
    change ‖stripTransform g ((y:ℂ)*Complex.I)‖ ≤ (A*r/|y|)^(n+1) at hh
    have habs : 0 < |y| := abs_pos.mpr hy
    have hab : A*r/|y|≤C*(n+1:ℕ)/|y| := by
      apply div_le_div_of_nonneg_right _ habs.le
      dsimp [C,r]
      have ht : 0≤(n+1:ℕ) := by omega
      push_cast
      field_simp
      nlinarith
    have hb : ‖stripTransform g ((y:ℂ)*Complex.I)‖ ≤ (C*(n+1:ℕ)/|y|)^(n+1) :=
      hh.trans (pow_le_pow_left₀ (by positivity) hab _)
    rw [stripTransform_convolution _ _ hgc' hgc',norm_mul,show 2*(n+1)=(n+1)+(n+1) by omega,pow_add]
    exact mul_le_mul hb hb (norm_nonneg _) (by positivity)

#print axioms fixed_probe_family
end Nightfall.V21.Native

```
## NativeCountInterval
```lean
import NativeNormalizedDivisor

noncomputable section
open NumberField Complex Set
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
namespace Nightfall.V21.Dedekind

/-- Lift unit-height local density to literal finite multisets of zero
    occurrences in any integer-radius window. This is the count input
    needed for dyadic summation of the exact compact spectral tail. -/
theorem normalizedNativeXi_window_count (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) :
    ∃ C:ℝ, 0≤C ∧ ∀ U:ℝ, ∀ M:ℕ, ∀ S:Finset ℂ,
      (∀ z∈S, normalizedNativeXi ξ z=0 ∧ |z.im-U|≤M) →
      ∑ z∈S, (xiDivisor (normalizedNativeXi ξ) z:ℝ) ≤
        (2*(M:ℝ)+1)*C*Real.log (|U|+M+2) := by
  classical
  obtain ⟨C,hC,hC1⟩ := normalizedNativeXi_local_count K ξ hξ
  refine ⟨C,hC,?_⟩
  intro U M S hS
  let j (z:ℂ) : ℤ := ⌊z.im-U⌋
  let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
  let m (z:ℂ) : ℝ := xiDivisor (normalizedNativeXi ξ) z
  have hm (z:ℂ) (hz:z∈S) : j z∈J := by
    have hh := abs_le.mp (hS z hz).2
    have h1 := Int.floor_le (z.im-U)
    have h2 : -(M:ℤ)≤j z := Int.le_floor.mpr (by push_cast; exact hh.1)
    have h3 : j z≤(M:ℤ) := by
      have hcast : (j z:ℝ)≤(M:ℝ) := h1.trans hh.2
      exact_mod_cast hcast
    exact Finset.mem_Icc.mpr ⟨h2,h3⟩
  have hf (i:ℤ) (hi:i∈J) : ∑ z ∈ S.filter (fun z=>j z=i),m z ≤ C*Real.log (|U|+M+2) := by
    have h := hC1 (U+(i:ℝ)) (S.filter (fun z=>j z=i)) (by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hl := Int.floor_le (z.im-U)
      have hh := Int.lt_floor_add_one (z.im-U)
      change (j z:ℝ)≤z.im-U at hl
      change z.im-U<(j z:ℝ)+1 at hh
      rw [hz'.2] at hl hh
      refine ⟨(hS z hz'.1).1,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    have hi' := Finset.mem_Icc.mp hi
    have ha : |(i:ℝ)|≤M := abs_le.mpr ⟨by exact_mod_cast hi'.1,by exact_mod_cast hi'.2⟩
    have hbound : |U+(i:ℝ)|+2≤|U|+M+2 := by linarith [abs_add_le U (i:ℝ),ha]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hbound) hC)
  change ∑ z∈S,m z≤_
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ J,C*Real.log (|U|+M+2) := Finset.sum_le_sum hf
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul,J,Int.card_Icc]
      have he : ((M:ℤ) + 1 - (-(M:ℤ))).toNat = 2*M+1 := by omega
      rw [he]
      push_cast
      ring

#print axioms normalizedNativeXi_window_count
end Nightfall.V21.Dedekind

```
