# NIGHTFALL v21 — concrete compact spectral filter and native Dedekind xi
January 2, 2027 UTC. Exact Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612; source-pinned GLN 9924a353b78b2920c20fdf585ae0e302d6206451.

## Verified results

A single, literal smooth compact normalized family is constructed by convolution of smooth compact seeds. It is real nonnegative, even, and has prescribed radius. Its bilateral Laplace transform is exactly a power of the seed transform on the whole complex plane (not only on the critical line). The actual tilts are Schwartz functions. Uniform inverse-frequency derivative-energy bounds give the exact power-decay upper bound in the strip. A finite Riesz shift product is built in the time domain, each translated transform factor is proved, and the actual outer sech test has nonnegative real transform throughout the strip, by the boundary cancellation and three-lines theorem: **no assumed boundary transform or assumed strip positivity.** Prime logarithms are integer-linearly independent and any finite collection of real centers admits a simultaneous positive isolation radius against every other log-integer point.

Separately, GLN's native trivial Hecke completed zeta has actual entire pole-cleared Xi(s) with exactly s(s-1), no shifted center. The ordinary Dedekind zeta identity and native pole-cleared nonvanishing imply that every actual Xi zero lies in the **open** critical strip, no RH assumption. These six named endpoints independently replayed.

52 filter endpoints and six actual Xi endpoints have passed independent Lean kernel replay, with exact axiom audit (only propext, Classical.choice, Quot.sound). This brings the unified checkpoint to 192 named independently replayed endpoints, counting earlier 134. These are certified statements, not a claim of 192 novel mathematical results.

Remaining work: quantitative full sinc window construction and exact prime-return coefficients (including normalization), the native right-line gammas and global contour explicit formula with actual uniform local zero-count estimate, the ramified character equivalence implication, and actual higher-rank classical automorphic fourth moments. No claim of complete v21 yet. Source pin of previous analytic and arithmetic archive unchanged.

## Audit and source

```text
'Nightfall.V21.Native.seed_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.seed_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.seed_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.normalized_smooth_filter_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.seed_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.seed_real_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.convolution_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.convolution_real_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_real_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smooth_positive_filter_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.stripTransform_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_laplace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.normalized_smooth_laplace_filter_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Nightfall.V21.Native.compact_transform_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_transform_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_transform_cmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_transform_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszShift_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszShift_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszShift_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszShift_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_stripTransform_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_stripTransform_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.compact_stripTransform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszFold_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszFold_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszFold_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.rieszFold_center_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.real_even_center_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.selfConvolution_center_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.sechTest_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.sechTest_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.sechTest_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.concrete_compact_riesz_strip_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.stripTransform_tilt_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.schwartz_fourier_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.schwartz_fourier_deriv_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.stripTransform_deriv_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.tilt_deriv_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.derivative_support_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.tilted_derivative_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.stripTransform_uniform_deriv_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.smoothPowers_strip_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.prime_log_integer_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.log_integer_frequency_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.log_integer_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Native.finite_log_integer_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]

'Nightfall.V21.Dedekind.actual_dedekind_xi_nonzero_closed_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_xi_zero_strict_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_xi_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_xi_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_xi_nonzero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_xi_zero_strip' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## SmoothFilter.lean

```lean
import PlancherelFilter
import Mathlib.Analysis.Calculus.BumpFunction.Normed

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap
namespace Nightfall.V21.Native

def compactSeed (b : ℝ) (hb : 0 < b) : ContDiffBump (0:ℝ) :=
  ⟨b/2,b,by positivity,by linarith⟩

/-- A literal normalized smooth compact window of prescribed radius. -/
def seedSchwartz (b : ℝ) (hb : 0 < b) : 𝓢(ℝ,ℂ) := by
  let φ := compactSeed b hb
  exact ((φ.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff_normed)

theorem seedSchwartz_apply (b : ℝ) (hb : 0 < b) (x : ℝ) :
    seedSchwartz b hb x = ((compactSeed b hb).normed volume x : ℂ) := rfl

theorem seed_mass (b : ℝ) (hb : 0 < b) :
    (∫ t : ℝ, seedSchwartz b hb t) = 1 := by
  simp_rw [seedSchwartz_apply]
  change (∫ t : ℝ, Complex.ofRealCLM ((compactSeed b hb).normed volume t)) = 1
  rw [Complex.ofRealCLM.integral_comp_comm (compactSeed b hb).integrable_normed,
    (compactSeed b hb).integral_normed]
  simp

theorem seed_support (b : ℝ) (hb : 0 < b) (x : ℝ)
    (hx : seedSchwartz b hb x ≠ 0) : |x| ≤ b := by
  have h : x ∈ Function.support ((compactSeed b hb).normed volume) := by
    rw [Function.mem_support]
    intro hz
    exact hx (by simp [seedSchwartz_apply,hz])
  rw [(compactSeed b hb).support_normed_eq, Real.ball_eq_Ioo, mem_Ioo] at h
  simp [compactSeed] at h
  exact abs_le.mpr ⟨h.1.le,h.2.le⟩

theorem seed_even (b : ℝ) (hb : 0 < b) (x : ℝ) :
    seedSchwartz b hb (-x) = seedSchwartz b hb x := by
  simp_rw [seedSchwartz_apply, (compactSeed b hb).normed_neg]

/-- An actual smooth n+1 fold convolution, not merely a product of proxy
    transform values. -/
def smoothPowers (g : 𝓢(ℝ,ℂ)) : ℕ → 𝓢(ℝ,ℂ)
  | 0 => g
  | n+1 => SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (smoothPowers g n) g

theorem smoothPowers_mass (g : 𝓢(ℝ,ℂ)) (hg : (∫ t : ℝ, g t) = 1) (n : ℕ) :
    (∫ t : ℝ, smoothPowers g n t) = 1 := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    simp only [smoothPowers, SchwartzMap.convolution_apply]
    rw [integral_convolution _ (smoothPowers g n).integrable g.integrable, ih,hg]
    simp

theorem smoothPowers_support (g : 𝓢(ℝ,ℂ)) (b : ℝ)
    (hg : ∀ t, g t ≠ 0 → |t| ≤ b) (n : ℕ) (x : ℝ)
    (hx : smoothPowers g n x ≠ 0) : |x| ≤ ((n:ℝ)+1)*b := by
  induction n generalizing x with
  | zero => simpa [smoothPowers] using hg x hx
  | succ n ih =>
    simp only [smoothPowers, SchwartzMap.convolution_apply] at hx
    have h := support_convolution_subset (L := ContinuousLinearMap.mul ℂ ℂ)
      (f := (smoothPowers g n : ℝ → ℂ)) (g := (g : ℝ → ℂ)) (show x ∈ Function.support _ from hx)
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    have h1 := ih y hy
    have h2 := hg z hz
    calc
      _ ≤ |y|+|z| := abs_add_le _ _
      _ ≤ ((n:ℝ)+1)*b+b := add_le_add h1 h2
      _ = _ := by push_cast; ring

theorem smoothPowers_fourier (g : 𝓢(ℝ,ℂ)) (n : ℕ) (ξ : ℝ) :
    𝓕 (smoothPowers g n : ℝ → ℂ) ξ = (𝓕 (g:ℝ → ℂ) ξ)^(n+1) := by
  induction n with
  | zero => simp [smoothPowers]
  | succ n ih =>
    have he : (smoothPowers g (n+1) : ℝ → ℂ) =
        ((smoothPowers g n : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (g : ℝ → ℂ)) := by
      ext t
      exact SchwartzMap.convolution_apply _ _ _ _
    rw [he, Real.fourier_mul_convolution_eq (smoothPowers g n).integrable g.integrable, ih]
    rfl

/-- A concrete smooth compact normalized family, with an exact transform
    factorization and prescribed support radius δ, for every n. -/
theorem normalized_smooth_filter_exists (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ g f : 𝓢(ℝ,ℂ), (∫ t : ℝ, f t) = 1 ∧
      (∀ t, f t ≠ 0 → |t| ≤ δ) ∧
      (∀ ξ, 𝓕 (f : ℝ → ℂ) ξ = (𝓕 (g : ℝ → ℂ) ξ)^(n+1)) := by
  let b : ℝ := δ/((n:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  let g := seedSchwartz b hb
  refine ⟨g,smoothPowers g n,smoothPowers_mass g (seed_mass b hb) n,?_ ,smoothPowers_fourier g n⟩
  intro t ht
  have hh := smoothPowers_support g b (seed_support b hb) n t ht
  have he : ((n:ℝ)+1)*b = δ := by dsimp [b]; field_simp
  exact he ▸ hh

#print axioms seed_mass
#print axioms seed_support
#print axioms seed_even
#print axioms smoothPowers_mass
#print axioms smoothPowers_support
#print axioms smoothPowers_fourier
#print axioms normalized_smooth_filter_exists
end Nightfall.V21.Native

```

## SmoothFilterProperties.lean

```lean
import SmoothFilter

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap Topology
namespace Nightfall.V21.Native

theorem seed_compact (b : ℝ) (hb : 0 < b) :
    HasCompactSupport (seedSchwartz b hb : ℝ → ℂ) := by
  exact ((compactSeed b hb).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero

theorem seed_real_nonneg (b : ℝ) (hb : 0 < b) (t : ℝ) :
    (seedSchwartz b hb t).im = 0 ∧ 0 ≤ (seedSchwartz b hb t).re := by
  rw [seedSchwartz_apply]
  exact ⟨by simp,(compactSeed b hb).nonneg_normed t⟩

theorem convolution_even (f g : 𝓢(ℝ,ℂ))
    (hf : ∀ t, f (-t) = f t) (hg : ∀ t, g (-t) = g t) (x : ℝ) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g (-x) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g x := by
  simp only [SchwartzMap.convolution_apply, MeasureTheory.convolution]
  rw [← integral_neg_eq_self (f := fun t : ℝ => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (-x-t)))]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hf]
  have hh : -x - -t = -(x-t) := by ring
  rw [hh,hg]

theorem convolution_real_nonneg (f g : 𝓢(ℝ,ℂ)) (hgc : HasCompactSupport (g:ℝ → ℂ))
    (hf : ∀ t, (f t).im = 0 ∧ 0 ≤ (f t).re)
    (hg : ∀ t, (g t).im = 0 ∧ 0 ≤ (g t).re) (x : ℝ) :
    (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g x).im = 0 ∧
      0 ≤ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g x).re := by
  have hi : Integrable (fun t : ℝ => (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x-t))) :=
    hgc.convolutionExists_right (ContinuousLinearMap.mul ℂ ℂ) f.integrable.locallyIntegrable g.continuous x
  simp only [SchwartzMap.convolution_apply, MeasureTheory.convolution]
  constructor
  · change Complex.imCLM (∫ t : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x-t))) = 0
    rw [← Complex.imCLM.integral_comp_comm hi]
    change (∫ t : ℝ, ((ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x-t))).im) = 0
    simp only [ContinuousLinearMap.mul_apply', Complex.mul_im, (hf _).1,(hg _).1,mul_zero,zero_mul,add_zero]
    simp
  · change 0 ≤ Complex.reCLM (∫ t : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x-t)))
    rw [← Complex.reCLM.integral_comp_comm hi]
    change 0 ≤ ∫ t : ℝ, ((ContinuousLinearMap.mul ℂ ℂ) (f t) (g (x-t))).re
    apply integral_nonneg
    intro t
    simp only [ContinuousLinearMap.mul_apply', Complex.mul_re,(hf _).1,(hg _).1,mul_zero,sub_zero]
    exact mul_nonneg (hf t).2 (hg (x-t)).2

theorem smoothPowers_even (g : 𝓢(ℝ,ℂ)) (hg : ∀ t, g (-t) = g t)
    (n : ℕ) (x : ℝ) : smoothPowers g n (-x) = smoothPowers g n x := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    exact convolution_even (smoothPowers g n) g ih hg x

theorem smoothPowers_real_nonneg (g : 𝓢(ℝ,ℂ))
    (hgc : HasCompactSupport (g:ℝ → ℂ))
    (hg : ∀ t, (g t).im = 0 ∧ 0 ≤ (g t).re)
    (n : ℕ) (x : ℝ) : (smoothPowers g n x).im = 0 ∧ 0 ≤ (smoothPowers g n x).re := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    exact convolution_real_nonneg (smoothPowers g n) g hgc ih hg x

/-- The single concrete family simultaneously has prescribed support,
    positive mass, evenness, nonnegativity and the exact convolution-power
    Fourier transform. -/
theorem smooth_positive_filter_exists (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ g f : 𝓢(ℝ,ℂ), (∫ t : ℝ, f t) = 1 ∧
      (∀ t, f t ≠ 0 → |t| ≤ δ) ∧
      (∀ t, f (-t) = f t) ∧
      (∀ t, (f t).im = 0 ∧ 0 ≤ (f t).re) ∧
      (∀ ξ, 𝓕 (f : ℝ → ℂ) ξ = (𝓕 (g : ℝ → ℂ) ξ)^(n+1)) := by
  let b : ℝ := δ/((n:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  let g := seedSchwartz b hb
  refine ⟨g,smoothPowers g n,smoothPowers_mass g (seed_mass b hb) n,?_,
    smoothPowers_even g (seed_even b hb) n,
    smoothPowers_real_nonneg g (seed_compact b hb) (seed_real_nonneg b hb) n,
    smoothPowers_fourier g n⟩
  intro t ht
  have hh := smoothPowers_support g b (seed_support b hb) n t ht
  have he : ((n:ℝ)+1)*b = δ := by dsimp [b]; field_simp
  exact he ▸ hh

#print axioms seed_compact
#print axioms seed_real_nonneg
#print axioms convolution_even
#print axioms convolution_real_nonneg
#print axioms smoothPowers_even
#print axioms smoothPowers_real_nonneg
#print axioms smooth_positive_filter_exists
end Nightfall.V21.Native

```

## SmoothLaplace.lean

```lean
import SmoothFilterProperties
import Mathlib.Analysis.Fourier.FourierTransformDeriv

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap Topology
namespace Nightfall.V21.Native

/-- An exponential tilt of a genuine smooth compact function is again a
    genuine Schwartz function. -/
def tiltSchwartz (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ))
    (w : ℂ) : 𝓢(ℝ,ℂ) :=
  (hg.mul_right (f' := fun t : ℝ => Complex.exp (w*(t:ℂ)))).toSchwartzMap
    ((g.smooth ⊤).mul (by
      exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))

theorem tiltSchwartz_apply (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ))
    (w : ℂ) (t : ℝ) : tiltSchwartz g hg w t = g t * Complex.exp (w*(t:ℂ)) := rfl

/-- Actual bilateral Laplace transform turns Schwartz convolution into
    multiplication, including off-critical-line tilts. -/
theorem stripTransform_convolution (f g : 𝓢(ℝ,ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ)) (w : ℂ) :
    stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g) w =
      stripTransform f w * stripTransform g w := by
  let F := tiltSchwartz f hf w
  let G := tiltSchwartz g hg w
  have hh (x : ℝ) : (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g x) *
      Complex.exp (w*(x:ℂ)) =
        ((F:ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (G:ℝ → ℂ)) x := by
    simp only [SchwartzMap.convolution_apply, MeasureTheory.convolution, ContinuousLinearMap.mul_apply']
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with t
    change f t * g (x-t) * Complex.exp (w*(x:ℂ)) =
      (f t * Complex.exp (w*(t:ℂ))) * (g (x-t) * Complex.exp (w*((x-t:ℝ):ℂ)))
    have hx : w*(x:ℂ) = w*(t:ℂ) + w*((x-t:ℝ):ℂ) := by push_cast; ring
    rw [hx,Complex.exp_add]
    ring
  unfold stripTransform
  simp_rw [hh]
  rw [integral_convolution _ F.integrable G.integrable]
  rfl

theorem smoothPowers_compact (g : 𝓢(ℝ,ℂ)) (b : ℝ)
    (hb : 0 ≤ b) (hg : ∀ t, g t ≠ 0 → |t| ≤ b) (n : ℕ) :
    HasCompactSupport (smoothPowers g n : ℝ → ℂ) := by
  apply HasCompactSupport.intro (K := Icc (-(((n:ℝ)+1)*b)) (((n:ℝ)+1)*b)) isCompact_Icc
  intro x h
  by_contra hx
  exact h (abs_le.mp (smoothPowers_support g b hg n x hx))

/-- The exact same compact family has a convolution-power transform
    throughout the complex plane, not merely for real Fourier frequencies. -/
theorem smoothPowers_laplace (g : 𝓢(ℝ,ℂ)) (b : ℝ)
    (hb : 0 ≤ b) (hg : ∀ t, g t ≠ 0 → |t| ≤ b) (n : ℕ) (w : ℂ) :
    stripTransform (smoothPowers g n) w = (stripTransform g w)^(n+1) := by
  have hgc : HasCompactSupport (g:ℝ → ℂ) := by simpa [smoothPowers] using smoothPowers_compact g b hb hg 0
  induction n with
  | zero => simp [smoothPowers]
  | succ n ih =>
    change stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (smoothPowers g n) g) w = _
    rw [stripTransform_convolution _ _ (smoothPowers_compact g b hb hg n) hgc,ih]
    rfl

theorem normalized_smooth_laplace_filter_exists (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ g f : 𝓢(ℝ,ℂ), (∫ t : ℝ, f t) = 1 ∧
      (∀ t, f t ≠ 0 → |t| ≤ δ) ∧
      (∀ t, f (-t) = f t) ∧
      (∀ t, (f t).im = 0 ∧ 0 ≤ (f t).re) ∧
      (∀ w : ℂ, stripTransform f w = (stripTransform g w)^(n+1)) := by
  let b : ℝ := δ/((n:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  let g := seedSchwartz b hb
  refine ⟨g,smoothPowers g n,smoothPowers_mass g (seed_mass b hb) n,?_,
    smoothPowers_even g (seed_even b hb) n,
    smoothPowers_real_nonneg g (seed_compact b hb) (seed_real_nonneg b hb) n,
    smoothPowers_laplace g b hb.le (seed_support b hb) n⟩
  intro t ht
  have hh := smoothPowers_support g b (seed_support b hb) n t ht
  have he : ((n:ℝ)+1)*b = δ := by dsimp [b]; field_simp
  exact he ▸ hh

#print axioms stripTransform_convolution
#print axioms smoothPowers_compact
#print axioms smoothPowers_laplace
#print axioms normalized_smooth_laplace_filter_exists
end Nightfall.V21.Native

```

## ConcreteRiesz.lean

```lean
import SmoothLaplace
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Set MeasureTheory ComplexConjugate Filter
open scoped Topology BigOperators Convolution SchwartzMap
namespace Nightfall.V21.Native

theorem compact_transform_integrable (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (w : ℂ) :
    Integrable (fun t : ℝ => g t * Complex.exp (w*(t:ℂ))) := by
  have h : Continuous (fun t : ℝ => g t * Complex.exp (w*Complex.ofRealCLM t)) := by fun_prop
  exact h.integrable_of_hasCompactSupport (hc.mul_right)

theorem compact_transform_shift (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (a : ℝ) (w : ℂ) :
    stripTransform (fun t => g (t-a)) w = Complex.exp (w*(a:ℂ))*stripTransform g w := by
  unfold stripTransform
  rw [← integral_add_right_eq_self (fun t : ℝ => g (t-a)*Complex.exp (w*(t:ℂ))) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem compact_transform_cmul (g : ℝ → ℂ) (c w : ℂ) :
    stripTransform (fun t => c*g t) w = c*stripTransform g w := by
  unfold stripTransform
  simp_rw [mul_assoc]
  rw [integral_const_mul]

theorem compact_transform_add (g h : ℝ → ℂ)
    (hg : Continuous g) (hh : Continuous h)
    (hc : HasCompactSupport g) (hd : HasCompactSupport h) (w : ℂ) :
    stripTransform (fun t => g t+h t) w = stripTransform g w + stripTransform h w := by
  unfold stripTransform
  simp_rw [add_mul]
  exact integral_add (compact_transform_integrable g hg hc w)
    (compact_transform_integrable h hh hd w)

def rieszShift (g : ℝ → ℂ) (lam θ : ℝ) : ℝ → ℂ :=
  fun t => (g t + (Complex.exp ((θ:ℂ)*Complex.I)/2)*g (t-lam)) +
    (Complex.exp ((-θ:ℝ)*Complex.I)/2)*g (t+lam)

theorem shift_compact (g : ℝ → ℂ) (hc : HasCompactSupport g) (a : ℝ) :
    HasCompactSupport (fun t => g (t-a)) :=
  hc.comp_homeomorph (Homeomorph.subRight a)

theorem rieszShift_continuous (g : ℝ → ℂ) (hg : Continuous g) (lam θ : ℝ) :
    Continuous (rieszShift g lam θ) := by unfold rieszShift; fun_prop

theorem rieszShift_compact (g : ℝ → ℂ) (hc : HasCompactSupport g) (lam θ : ℝ) :
    HasCompactSupport (rieszShift g lam θ) := by
  have hp : HasCompactSupport (fun t => g (t-lam)) := shift_compact g hc lam
  have hm : HasCompactSupport (fun t => g (t+lam)) := by simpa [sub_neg_eq_add] using shift_compact g hc (-lam)
  exact (hc.add hp.mul_left).add hm.mul_left

theorem rieszShift_hermitian (g : ℝ → ℂ) (hs : ∀ t, g (-t) = conj (g t))
    (lam θ t : ℝ) : rieszShift g lam θ (-t) = conj (rieszShift g lam θ t) := by
  unfold rieszShift
  rw [show -t-lam = -(t+lam) by ring, show -t+lam = -(t-lam) by ring]
  rw [hs,hs,hs]
  have h1 : conj (Complex.exp ((θ:ℂ)*Complex.I)/2) =
      Complex.exp ((-θ:ℝ)*Complex.I)/2 := by
    rw [map_div₀, ← Complex.exp_conj, map_mul]
    simp [map_ofNat, mul_neg, neg_mul]
  have h2 : conj (Complex.exp ((-θ:ℝ)*Complex.I)/2) =
      Complex.exp ((θ:ℂ)*Complex.I)/2 := by
    rw [map_div₀, ← Complex.exp_conj, map_mul]
    simp [map_ofNat]
  simp only [map_add,map_mul,h1,h2]
  ring

/-- Exact translated Riesz step in actual integrals: multiplication by
    1+cos(y lam+θ) on the central Fourier line. -/
theorem rieszShift_transform (g : ℝ → ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (lam θ y : ℝ) :
    stripTransform (rieszShift g lam θ) ((y:ℂ)*Complex.I) =
      ((1+Real.cos (y*lam+θ):ℝ):ℂ)*stripTransform g ((y:ℂ)*Complex.I) := by
  let c := Complex.exp ((θ:ℂ)*Complex.I)/2
  let d := Complex.exp ((-θ:ℝ)*Complex.I)/2
  have hp : HasCompactSupport (fun t => g (t-lam)) := shift_compact g hc lam
  have hm : HasCompactSupport (fun t => g (t+lam)) := by simpa [sub_neg_eq_add] using shift_compact g hc (-lam)
  change stripTransform (fun t => (g t+c*g (t-lam))+d*g (t+lam)) _ = _
  have hcp : HasCompactSupport (fun t => c*g (t-lam)) := hp.mul_left
  have hcm : HasCompactSupport (fun t => d*g (t+lam)) := hm.mul_left
  have hsum : HasCompactSupport (fun t => g t+c*g (t-lam)) := hc.add hcp
  rw [compact_transform_add (fun t => g t+c*g (t-lam)) (fun t => d*g (t+lam))
      (by fun_prop) (by fun_prop) hsum hcm,
    compact_transform_add g (fun t => c*g (t-lam)) hg (by fun_prop) hc hcp,
    compact_transform_cmul, compact_transform_cmul,compact_transform_shift g hg hc lam]
  have hm' : stripTransform (fun t => g (t+lam)) ((y:ℂ)*Complex.I) =
    Complex.exp (((y:ℂ)*Complex.I)*((-lam:ℝ):ℂ))*stripTransform g ((y:ℂ)*Complex.I) := by
    simpa [sub_neg_eq_add] using compact_transform_shift g hg hc (-lam) ((y:ℂ)*Complex.I)
  rw [hm']
  unfold c d
  rw [show ((1+Real.cos (y*lam+θ):ℝ):ℂ) = 1+Complex.cos (((y:ℂ)*(lam:ℂ)+(θ:ℂ))) by push_cast; simp,
    Complex.cos]
  rw [show (((y:ℂ)*(lam:ℂ)+(θ:ℂ))*Complex.I) = (θ:ℂ)*Complex.I+((y:ℂ)*Complex.I)*(lam:ℂ) by ring,
    show -((y:ℂ)*(lam:ℂ)+(θ:ℂ))*Complex.I =
      ((-θ:ℝ):ℂ)*Complex.I+((y:ℂ)*Complex.I)*((-lam:ℝ):ℂ) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_add]
  ring

#print axioms compact_transform_integrable
#print axioms compact_transform_shift
#print axioms compact_transform_cmul
#print axioms compact_transform_add
#print axioms rieszShift_continuous
#print axioms rieszShift_compact
#print axioms rieszShift_hermitian
#print axioms rieszShift_transform
end Nightfall.V21.Native

```

## EntireCompactTransform.lean

```lean
import ConcreteRiesz
open Set MeasureTheory Filter
open scoped Topology
namespace Nightfall.V21.Native

/-- A continuous compactly supported actual test has an entire bilateral
    Laplace transform, with its derivative certified by dominated
    differentiation. -/
theorem compact_stripTransform_hasDerivAt (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (w : ℂ) :
    HasDerivAt (stripTransform g)
      (∫ t : ℝ, g t * ((t:ℂ)*Complex.exp (w*(t:ℂ)))) w := by
  obtain ⟨b, hb⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℝ)
  let B : ℝ := |b|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hs (t : ℝ) (ht : g t ≠ 0) : |t| ≤ B := by
    have hh := hb (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
    dsimp [B]
    linarith [le_abs_self b]
  unfold stripTransform
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun t : ℝ => ‖g t‖*(B*Real.exp ((‖w‖+1)*B)))
    (F := fun z t => g t * Complex.exp (z*(t:ℂ)))
    (F' := fun z t => g t * ((t:ℂ)*Complex.exp (z*(t:ℂ))))
    (Metric.ball_mem_nhds w (by norm_num : (0:ℝ)<1)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun z => (hg.mul (by fun_prop)).aestronglyMeasurable
  · exact compact_transform_integrable g hg hc w
  · exact (hg.mul (by fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ (fun t z hz => ?_)
    by_cases ht : g t = 0
    · simp [ht]
    have ht' := hs t ht
    have hz' : ‖z‖ ≤ ‖w‖+1 := by
      have hh : ‖z-w‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
      have htriangle := norm_sub_le z w
      have ht2 := norm_add_le (z-w) w
      rw [sub_add_cancel] at ht2
      linarith
    have hze : z.re*(t:ℝ) ≤ (‖w‖+1)*B := by
      calc
        _ ≤ |z.re*t| := le_abs_self _
        _ = |z.re| *|t| := abs_mul _ _
        _ ≤ (‖w‖+1)*B := mul_le_mul
          ((Complex.abs_re_le_norm z).trans hz') ht' (abs_nonneg _) (by positivity)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht' (Real.exp_le_exp.mpr hze)
      (Real.exp_pos _).le hB.le) (norm_nonneg _)
  · exact (hg.integrable_of_hasCompactSupport hc).norm.mul_const _
  · refine ae_of_all _ (fun t z _ => ?_)
    have hh := ((hasDerivAt_id z).mul_const (t:ℂ)).cexp.const_mul (g t)
    simpa [mul_comm] using hh

theorem compact_stripTransform_entire (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) : Differentiable ℂ (stripTransform g) :=
  fun z => (compact_stripTransform_hasDerivAt g hg hc z).differentiableAt

/-- One uniform strip bound follows directly from compact support, without
    assuming boundedness of the transform. -/
theorem compact_stripTransform_bound (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ t : ℝ, g t ≠ 0 → |t| ≤ b)
    (w : ℂ) (hw : |w.re| ≤ 1/2) :
    ‖stripTransform g w‖ ≤ Real.exp (b/2)*(∫ t : ℝ, ‖g t‖) := by
  unfold stripTransform
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hg.integrable_of_hasCompactSupport hc).norm.const_mul _)
  refine ae_of_all _ (fun t => ?_)
  by_cases ht : g t = 0
  · simp [ht]
  have hh : w.re*t ≤ b/2 := by
    calc
      _ ≤ |w.re*t| := le_abs_self _
      _ = |w.re| *|t| := abs_mul _ _
      _ ≤ (1/2)*b := mul_le_mul hw (hs t ht) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (norm_nonneg _)

#print axioms compact_stripTransform_hasDerivAt
#print axioms compact_stripTransform_entire
#print axioms compact_stripTransform_bound
end Nightfall.V21.Native

```

## CompactRieszPositive.lean

```lean
import EntireCompactTransform

noncomputable section
open Set MeasureTheory ComplexConjugate Filter
open scoped Topology BigOperators Convolution SchwartzMap
namespace Nightfall.V21.Native

def rieszFold (g : ℝ → ℂ) : List (ℝ×ℝ) → ℝ → ℂ
  | [] => g
  | q::qs => rieszShift (rieszFold g qs) q.1 q.2

theorem rieszFold_continuous (g : ℝ → ℂ) (hg : Continuous g) (qs : List (ℝ×ℝ)) :
    Continuous (rieszFold g qs) := by
  induction qs with
  | nil => exact hg
  | cons q qs ih => exact rieszShift_continuous _ ih _ _

theorem rieszFold_compact (g : ℝ → ℂ) (hc : HasCompactSupport g) (qs : List (ℝ×ℝ)) :
    HasCompactSupport (rieszFold g qs) := by
  induction qs with
  | nil => exact hc
  | cons q qs ih => exact rieszShift_compact _ ih _ _

theorem rieszFold_hermitian (g : ℝ → ℂ) (hs : ∀ t, g (-t) = conj (g t))
    (qs : List (ℝ×ℝ)) : ∀ t, rieszFold g qs (-t) = conj (rieszFold g qs t) := by
  induction qs with
  | nil => exact hs
  | cons q qs ih => exact rieszShift_hermitian _ ih _ _

theorem rieszFold_center_positive (g : ℝ → ℂ)
    (hg : Continuous g) (hc : HasCompactSupport g)
    (hp : ∀ y : ℝ, 0 ≤ (stripTransform g ((y:ℂ)*Complex.I)).re)
    (qs : List (ℝ×ℝ)) (y : ℝ) :
    0 ≤ (stripTransform (rieszFold g qs) ((y:ℂ)*Complex.I)).re := by
  induction qs with
  | nil => exact hp y
  | cons q qs ih =>
    change 0 ≤ (stripTransform (rieszShift (rieszFold g qs) q.1 q.2) _).re
    rw [rieszShift_transform _ (rieszFold_continuous _ hg _) (rieszFold_compact _ hc _),
      Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (by linarith [Real.neg_one_le_cos (y*q.1+q.2)]) ih

theorem real_even_center_transform (g : ℝ → ℂ)
    (he : ∀ t, g (-t) = g t) (hr : ∀ t, (g t).im = 0) (y : ℝ) :
    (stripTransform g ((y:ℂ)*Complex.I)).im = 0 := by
  have hs (t : ℝ) : g (-t) = conj (g t) := by
    rw [he]
    apply Complex.ext <;> simp [hr]
  have h := transform_conj_reflect g 0 y hs
  have hm := congrArg Complex.im h
  simp at hm
  linarith

theorem selfConvolution_center_positive (g : 𝓢(ℝ,ℂ))
    (hc : HasCompactSupport (g:ℝ → ℂ))
    (he : ∀ t, g (-t) = g t) (hr : ∀ t, (g t).im = 0) (y : ℝ) :
    0 ≤ (stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g) ((y:ℂ)*Complex.I)).re := by
  rw [stripTransform_convolution _ _ hc hc,Complex.mul_re,real_even_center_transform _ he hr]
  simp [mul_self_nonneg]

/-- Actual compact Riesz test with the outer real hyperbolic-secant factor. -/
def sechTest (g : ℝ → ℂ) : ℝ → ℂ :=
  fun t => g t / Complex.cosh ((1/2:ℝ)*(t:ℂ))

theorem sechTest_continuous (g : ℝ → ℂ) (hg : Continuous g) :
    Continuous (sechTest g) := by
  apply hg.div
  · fun_prop
  · intro t
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

theorem sechTest_compact (g : ℝ → ℂ) (hc : HasCompactSupport g) :
    HasCompactSupport (sechTest g) := by
  apply hc.mono
  intro t ht hz
  exact ht (by simp [sechTest,hz])

theorem sechTest_hermitian (g : ℝ → ℂ) (hs : ∀ t, g (-t) = conj (g t))
    (t : ℝ) : sechTest g (-t) = conj (sechTest g t) := by
  unfold sechTest
  rw [hs,map_div₀,← Complex.cosh_conj, map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  rw [mul_neg, Complex.cosh_neg]

/-- Strip positivity for a concrete compact Riesz construction: smooth seed
    self-convolution, arbitrary finite Riesz shifts, then outer sech.
    The boundaries and entire transform are proved, not assumed. -/
theorem concrete_compact_riesz_strip_positive (g : 𝓢(ℝ,ℂ))
    (b : ℝ) (hb : 0 ≤ b)
    (hg : ∀ t, g t ≠ 0 → |t| ≤ b)
    (he : ∀ t, g (-t) = g t) (hr : ∀ t, (g t).im = 0 ∧ 0 ≤ (g t).re)
    (qs : List (ℝ×ℝ)) (w : ℂ) (hw : |w.re| ≤ 1/2) :
    0 ≤ (stripTransform (sechTest (rieszFold
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g) qs)) w).re := by
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g
  have hc : HasCompactSupport (g:ℝ → ℂ) := by simpa [smoothPowers] using smoothPowers_compact g b hb hg 0
  have hfc : HasCompactSupport (f:ℝ → ℂ) := smoothPowers_compact g b hb hg 1
  have hsym (t : ℝ) : f (-t) = conj (f t) := by
    have hfe : f (-t) = f t := convolution_even g g he he t
    rw [hfe]
    have hi : (f t).im = 0 := (convolution_real_nonneg g g hc hr hr t).1
    apply Complex.ext <;> simp [hi]
  let G := rieszFold (f:ℝ → ℂ) qs
  let H := sechTest G
  have hGc := rieszFold_compact _ hfc qs
  have hGcon := rieszFold_continuous _ f.continuous qs
  have hHc := sechTest_compact G hGc
  have hHcon := sechTest_continuous G hGcon
  have hHsym := sechTest_hermitian G (rieszFold_hermitian _ hsym qs)
  have hGp (y : ℝ) := rieszFold_center_positive _ f.continuous hfc
    (selfConvolution_center_positive g hc he (fun t => (hr t).1)) qs y
  let Φ := stripTransform H
  have hΦ := compact_stripTransform_entire H hHcon hHc
  obtain ⟨B,hB⟩ := hHc.isCompact.isBounded.subset_closedBall (0:ℝ)
  let C := |B|+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsup (t : ℝ) (ht : H t ≠ 0) : |t| ≤ C := by
    have hh := hB (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, Real.dist_eq,sub_zero] at hh
    dsimp [C]; linarith [le_abs_self B]
  have hbound (z : ℂ) (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip (-1/2) (1/2)) :
      ‖Φ z‖ ≤ Real.exp (C/2)*(∫ t : ℝ, ‖H t‖) := by
    change -1/2 ≤ z.re ∧ z.re ≤ 1/2 at hz
    exact compact_stripTransform_bound H hHcon hHc C hC hsup z
      (abs_le.mpr (by constructor <;> linarith [hz.1,hz.2]))
  have hb (y : ℝ) := sech_boundary_cancellation G H y (fun _ => rfl)
    hHsym (compact_transform_integrable H hHcon hHc _)
      (compact_transform_integrable H hHcon hHc _)
  have hleft (z : ℂ) (hz : z.re = -1/2) : 0 ≤ (Φ z).re := by
    have heq : z = ((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im] <;> norm_num
    rw [heq]
    exact by rw [show (Φ (((-(1/2):ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re = (stripTransform G ((z.im:ℂ)*Complex.I)).re from (hb z.im).2]; exact hGp z.im
  have hright (z : ℂ) (hz : z.re = 1/2) : 0 ≤ (Φ z).re := by
    have heq : z = ((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [hz,Complex.mul_re,Complex.mul_im] <;> norm_num
    rw [heq]
    exact by rw [show (Φ (((1/2:ℝ):ℂ)+(z.im:ℂ)*Complex.I)).re = (stripTransform G ((z.im:ℂ)*Complex.I)).re from (hb z.im).1]; exact hGp z.im
  exact strip_re_nonneg Φ (-1/2) (1/2) _ (by norm_num)
    hΦ.diffContOnCl hbound hleft hright (by
      change -1/2 ≤ w.re ∧ w.re ≤ 1/2
      exact ⟨by linarith [(abs_le.mp hw).1], (abs_le.mp hw).2⟩)

#print axioms rieszFold_center_positive
#print axioms real_even_center_transform
#print axioms selfConvolution_center_positive
#print axioms sechTest_continuous
#print axioms sechTest_compact
#print axioms sechTest_hermitian
#print axioms concrete_compact_riesz_strip_positive
end Nightfall.V21.Native

```

## TiltDecay.lean

```lean
import SmoothLaplace
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap
namespace Nightfall.V21.Native

theorem stripTransform_tilt_fourier (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (g:ℝ → ℂ)) (a y : ℝ) :
    stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I) =
      𝓕 (tiltSchwartz g hg (a:ℂ) : ℝ → ℂ) (-y/(2*Real.pi)) := by
  unfold stripTransform
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with t
  rw [tiltSchwartz_apply]
  simp only [RCLike.inner_apply', conj_trivial, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have he : -2*Real.pi*(t*(-y/(2*Real.pi))) = y*t := by field_simp <;> ring
  rw [he,show ((a:ℂ)+(y:ℂ)*Complex.I)*(t:ℂ) =
      (a:ℂ)*(t:ℂ)+((y*t:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_add]
  ring

theorem schwartz_fourier_norm_le (g : 𝓢(ℝ,ℂ)) (ξ : ℝ) :
    ‖𝓕 (g:ℝ → ℂ) ξ‖ ≤ ∫ t : ℝ, ‖g t‖ := by
  rw [Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Circle.norm_smul]
  exact le_rfl

theorem schwartz_fourier_deriv_decay (g : 𝓢(ℝ,ℂ)) (ξ : ℝ) (hξ : ξ ≠ 0) :
    ‖𝓕 (g:ℝ → ℂ) ξ‖ ≤
      (∫ t : ℝ, ‖deriv (g:ℝ → ℂ) t‖)/(2*Real.pi*|ξ|) := by
  let G := SchwartzMap.derivCLM ℂ ℂ g
  have hG : (G:ℝ → ℂ) = deriv (g:ℝ → ℂ) := rfl
  have h := congrFun (Real.fourier_deriv g.integrable g.differentiable G.integrable) ξ
  have hnorm := schwartz_fourier_norm_le G ξ
  rw [hG,h] at hnorm
  simp only [smul_eq_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hnorm
  have hπ := Real.pi_pos
  have hden : 0 < 2*Real.pi*|ξ| := by positivity
  rw [le_div_iff₀ hden]
  have he : ‖(2:ℂ) * (Real.pi:ℂ)‖ = 2*Real.pi := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  -- Normalize all cast factors explicitly.
  simpa [Complex.norm_ofNat,abs_of_pos hπ,mul_assoc,mul_left_comm,mul_comm] using hnorm

/-- Actual tilted transform has reciprocal frequency decay with a finite
    explicitly represented derivative-energy constant. -/
theorem stripTransform_deriv_decay (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (g:ℝ → ℂ)) (a y : ℝ) (hy : y ≠ 0) :
    ‖stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (∫ t : ℝ, ‖deriv (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) t‖)/|y| := by
  rw [stripTransform_tilt_fourier g hg a y]
  have h := schwartz_fourier_deriv_decay (tiltSchwartz g hg (a:ℂ)) (-y/(2*Real.pi))
    (div_ne_zero (neg_ne_zero.mpr hy) (by positivity))
  have he : 2*Real.pi*|-y/(2*Real.pi)| = |y| := by
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    field_simp
  simpa [he] using h

#print axioms stripTransform_tilt_fourier
#print axioms schwartz_fourier_norm_le
#print axioms schwartz_fourier_deriv_decay
#print axioms stripTransform_deriv_decay
end Nightfall.V21.Native

```

## UniformTiltDecay.lean

```lean
import TiltDecay
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap
namespace Nightfall.V21.Native

theorem tilt_deriv_formula (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ))
    (a t : ℝ) : deriv (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) t =
      (deriv (g:ℝ → ℂ) t + (a:ℂ)*g t)*Complex.exp ((a:ℂ)*(t:ℂ)) := by
  have h := (g.hasDerivAt t).mul
    (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (a:ℂ)).cexp)
  have he : (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) =
      fun t => g t*Complex.exp ((a:ℂ)*(t:ℂ)) := rfl
  rw [he]
  change deriv ((g:ℝ → ℂ) * (fun x : ℝ => Complex.exp ((a:ℂ)*Complex.ofRealCLM x))) t = _
  rw [h.deriv]
  simp
  ring

theorem derivative_support_bound (g : 𝓢(ℝ,ℂ)) (b : ℝ)
    (hs : ∀ t, g t ≠ 0 → |t| ≤ b) (t : ℝ) (ht : deriv (g:ℝ → ℂ) t ≠ 0) :
    |t| ≤ b := by
  have hsub : Function.support (g:ℝ → ℂ) ⊆ {t | |t| ≤ b} := fun _ ht => hs _ ht
  have ht' := support_deriv_subset (f := (g:ℝ → ℂ)) ht
  exact (closure_minimal hsub (isClosed_le continuous_abs continuous_const)) ht'

/-- Uniform energy for every tilt in the critical strip; the derivative
    constant is fixed by the actual compact seed and its actual derivative. -/
theorem tilted_derivative_energy (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ))
    (b a : ℝ) (hs : ∀ t, g t ≠ 0 → |t| ≤ b) (ha : |a| ≤ 1/2) :
    (∫ t : ℝ, ‖deriv (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) t‖) ≤
      Real.exp (b/2)*((∫ t : ℝ, ‖deriv (g:ℝ → ℂ) t‖) +
      (1/2)*(∫ t : ℝ, ‖g t‖)) := by
  let G := SchwartzMap.derivCLM ℂ ℂ (tiltSchwartz g hg (a:ℂ))
  let g' := SchwartzMap.derivCLM ℂ ℂ g
  have hi : Integrable (fun t : ℝ => ‖deriv (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) t‖) :=
    G.integrable.norm
  have hj : Integrable (fun t : ℝ => ‖deriv (g:ℝ → ℂ) t‖) := g'.integrable.norm
  rw [← integral_const_mul _ (fun t : ℝ => ‖g t‖),
      ← integral_add hj (g.integrable.norm.const_mul _),
      ← integral_const_mul]
  apply integral_mono hi ((hj.add (g.integrable.norm.const_mul _)).const_mul _)
  intro t
  change ‖deriv (tiltSchwartz g hg (a:ℂ):ℝ → ℂ) t‖ ≤ Real.exp (b/2)*(‖deriv (g:ℝ → ℂ) t‖ + (1/2)*‖g t‖)
  rw [tilt_deriv_formula]
  by_cases h1 : g t = 0
  · by_cases h2 : deriv (g:ℝ → ℂ) t = 0
    · simp [h1,h2]
    · have ht := derivative_support_bound g b hs t h2
      have hexp : Real.exp (a*t) ≤ Real.exp (b/2) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ |a*t| := le_abs_self _
          _ = |a| *|t| := abs_mul _ _
          _ ≤ (1/2)*b := mul_le_mul ha ht (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      simp only [h1,mul_zero,add_zero,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,sub_zero,norm_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  · have ht := hs t h1
    have hexp : Real.exp (a*t) ≤ Real.exp (b/2) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ |a*t| := le_abs_self _
        _ = |a| *|t| := abs_mul _ _
        _ ≤ (1/2)*b := mul_le_mul ha ht (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    rw [mul_comm]
    apply mul_le_mul hexp _ (norm_nonneg _) (Real.exp_pos _).le
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (norm_nonneg (g t)))

theorem stripTransform_uniform_deriv_decay (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (g:ℝ → ℂ)) (b a y : ℝ)
    (hs : ∀ t, g t ≠ 0 → |t| ≤ b) (ha : |a| ≤ 1/2) (hy : y ≠ 0) :
    ‖stripTransform g ((a:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (Real.exp (b/2)*((∫ t : ℝ, ‖deriv (g:ℝ → ℂ) t‖) +
      (1/2)*(∫ t : ℝ, ‖g t‖)))/|y| :=
  (stripTransform_deriv_decay g hg a y hy).trans
    (div_le_div_of_nonneg_right (tilted_derivative_energy g hg b a hs ha) (abs_nonneg _))

/-- The same actual normalized convolution-power family enjoys a uniform
    power tail in the entire critical strip, with explicit derivative energy
    of the given seed. -/
theorem smoothPowers_strip_decay (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (g:ℝ → ℂ)) (b a y : ℝ) (n : ℕ)
    (hb : 0 ≤ b) (hs : ∀ t, g t ≠ 0 → |t| ≤ b) (ha : |a| ≤ 1/2) (hy : y ≠ 0) :
    ‖stripTransform (smoothPowers g n) ((a:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      ((Real.exp (b/2)*((∫ t : ℝ, ‖deriv (g:ℝ → ℂ) t‖) +
      (1/2)*(∫ t : ℝ, ‖g t‖)))/|y|)^(n+1) := by
  rw [smoothPowers_laplace g b hb hs, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (stripTransform_uniform_deriv_decay g hg b a y hs ha hy) _

#print axioms tilt_deriv_formula
#print axioms derivative_support_bound
#print axioms tilted_derivative_energy
#print axioms stripTransform_uniform_deriv_decay
#print axioms smoothPowers_strip_decay
end Nightfall.V21.Native

```

## PrimeLogIsolation.lean

```lean
import SmoothFilter
import Mathlib.Data.Nat.Factorization.Basic

open Finset Set
open scoped BigOperators
namespace Nightfall.V21.Native

/-- Exact independence of logarithms of rational primes over the integers.
    The proof reduces to unique factorization of two actual integers. -/
theorem prime_log_integer_independent (P : Finset Nat.Primes) (z : Nat.Primes → ℤ)
    (h : ∑ p ∈ P, (z p:ℝ)*Real.log (p:ℕ) = 0) :
    ∀ p ∈ P, z p = 0 := by
  classical
  let a (p : Nat.Primes) := (z p).toNat
  let b (p : Nat.Primes) := (-z p).toNat
  have hab (p : Nat.Primes) : (a p:ℤ)-(b p:ℤ) = z p := by
    dsimp [a,b]
    omega
  have hs : (∑ p ∈ P,(a p:ℝ)*Real.log (p:ℕ)) =
      (∑ p ∈ P,(b p:ℝ)*Real.log (p:ℕ)) := by
    have hh : ∑ p ∈ P,((a p:ℝ)-(b p:ℝ))*Real.log (p:ℕ) = 0 := by
      convert h using 1
      apply sum_congr rfl
      intro p hp
      have he : (a p:ℝ)-(b p:ℝ) = (z p:ℝ) := by exact_mod_cast hab p
      rw [he]
    simp_rw [sub_mul,Finset.sum_sub_distrib] at hh
    exact sub_eq_zero.mp hh
  let A : ℕ := ∏ p ∈ P, (p:ℕ)^(a p)
  let B : ℕ := ∏ p ∈ P, (p:ℕ)^(b p)
  have hA : 0 < A := Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)
  have hB : 0 < B := Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)
  have hlogA : Real.log (A:ℝ) = ∑ p ∈ P,(a p:ℝ)*Real.log (p:ℕ) := by
    unfold A
    rw [Nat.cast_prod,Real.log_prod]
    · simp_rw [Nat.cast_pow,Real.log_pow]
    · intro p hp; exact_mod_cast (pow_ne_zero _ (show Nat.Prime (p:ℕ) from p.prop).ne_zero : (p:ℕ) ^ a p ≠ 0)
  have hlogB : Real.log (B:ℝ) = ∑ p ∈ P,(b p:ℝ)*Real.log (p:ℕ) := by
    unfold B
    rw [Nat.cast_prod,Real.log_prod]
    · simp_rw [Nat.cast_pow,Real.log_pow]
    · intro p hp; exact_mod_cast (pow_ne_zero _ (show Nat.Prime (p:ℕ) from p.prop).ne_zero : (p:ℕ) ^ b p ≠ 0)
  have he : (A:ℝ) = (B:ℝ) := Real.log_injOn_pos (by change (0:ℝ) < A; exact_mod_cast hA) (by change (0:ℝ) < B; exact_mod_cast hB)
    (hlogA.trans (hs.trans hlogB.symm))
  have hAB : A = B := by exact_mod_cast he
  intro p hp
  have ha : A.factorization p = a p := by
    unfold A
    rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.prop.ne_zero)]
    rw [sum_eq_single p]
    · exact Nat.factorization_pow_self (show Nat.Prime (p:ℕ) from p.prop)
    · intro q hq hne
      rw [q.prop.factorization_pow]
      simp [Finsupp.single_apply,show (q:ℕ) ≠ (p:ℕ) from fun he => hne (Subtype.ext he)]
    · exact fun h => (h hp).elim
  have hb : B.factorization p = b p := by
    unfold B
    rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.prop.ne_zero)]
    rw [sum_eq_single p]
    · exact Nat.factorization_pow_self (show Nat.Prime (p:ℕ) from p.prop)
    · intro q hq hne
      rw [q.prop.factorization_pow]
      simp [Finsupp.single_apply,show (q:ℕ) ≠ (p:ℕ) from fun he => hne (Subtype.ext he)]
    · exact fun h => (h hp).elim
  have eq : a p = b p := by rw [← ha,← hb,hAB]
  have hh := hab p
  rw [eq,sub_self] at hh
  exact hh.symm

/-- Every bounded interval contains only finitely many log-integer
    frequencies. This lets one pick an exact positive isolation radius
    simultaneously for any finite collection of real shifts. -/
theorem log_integer_frequency_finite (M : ℝ) :
    {n : ℕ | 0 < n ∧ Real.log n ≤ M}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp M)
  apply (Finset.range (N+1)).finite_toSet.subset
  intro n hn
  have h := Real.exp_le_exp.mpr hn.2
  rw [Real.exp_log (by exact_mod_cast hn.1 : 0 < (n:ℝ))] at h
  have hnN : n < N := by exact_mod_cast h.trans_lt hN
  exact Finset.mem_range.mpr (by omega)

theorem log_integer_isolation (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → Real.log n ≠ c →
      δ ≤ |Real.log n-c| := by
  classical
  let T := (log_integer_frequency_finite (c+1)).toFinset
  let S := T.filter (fun n : ℕ => Real.log n ≠ c)
  by_cases hS : S.Nonempty
  · let d : ℝ := S.inf' hS (fun n => |Real.log n-c|)
    have hd : 0 < d := by
      exact (Finset.lt_inf'_iff hS).2 (fun n hn => abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hn).2))
    refine ⟨min d 1,lt_min hd (by norm_num),?_⟩
    intro n hn hneq
    by_cases h : Real.log n ≤ c+1
    · have hmem : n ∈ S := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset (log_integer_frequency_finite (c+1))).mpr ⟨hn,h⟩,hneq⟩
      exact (min_le_left _ _).trans (Finset.inf'_le _ hmem)
    · have hh : 1 ≤ |Real.log n-c| := by
        exact (show 1 ≤ Real.log n-c by linarith).trans (le_abs_self _)
      exact (min_le_right _ _).trans hh
  · refine ⟨1,by norm_num,?_⟩
    intro n hn hneq
    have h : ¬ Real.log n ≤ c+1 := by
      intro hh
      exact hS ⟨n,Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset (log_integer_frequency_finite (c+1))).mpr ⟨hn,hh⟩,hneq⟩⟩
    exact (show 1 ≤ Real.log n-c by linarith).trans (le_abs_self _)

theorem finite_log_integer_isolation {ι : Type*} (P : Finset ι) (c : ι → ℝ) :
    ∃ δ > 0, ∀ i ∈ P, ∀ n : ℕ, 0 < n → Real.log n ≠ c i →
      δ ≤ |Real.log n-c i| := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i P hi ih =>
    obtain ⟨δ,hδ,hP⟩ := ih
    obtain ⟨d,hd,h⟩ := log_integer_isolation (c i)
    refine ⟨min δ d,lt_min hδ hd,?_⟩
    intro j hj n hn hneq
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (min_le_right _ _).trans (h n hn hneq)
    · exact (min_le_left _ _).trans (hP j hj' n hn hneq)

#print axioms prime_log_integer_independent
#print axioms log_integer_frequency_finite
#print axioms log_integer_isolation
#print axioms finite_log_integer_isolation
end Nightfall.V21.Native

```

## SmoothRieszAudit.lean

```lean
import CompactRieszPositive
import UniformTiltDecay
import PrimeLogIsolation
open Nightfall.V21.Native
#print axioms seed_mass
#print axioms seed_support
#print axioms seed_even
#print axioms smoothPowers_mass
#print axioms smoothPowers_support
#print axioms smoothPowers_fourier
#print axioms normalized_smooth_filter_exists
#print axioms seed_compact
#print axioms seed_real_nonneg
#print axioms convolution_even
#print axioms convolution_real_nonneg
#print axioms smoothPowers_even
#print axioms smoothPowers_real_nonneg
#print axioms smooth_positive_filter_exists
#print axioms stripTransform_convolution
#print axioms smoothPowers_compact
#print axioms smoothPowers_laplace
#print axioms normalized_smooth_laplace_filter_exists
#print axioms compact_transform_integrable
#print axioms compact_transform_shift
#print axioms compact_transform_cmul
#print axioms compact_transform_add
#print axioms rieszShift_continuous
#print axioms rieszShift_compact
#print axioms rieszShift_hermitian
#print axioms rieszShift_transform
#print axioms compact_stripTransform_hasDerivAt
#print axioms compact_stripTransform_entire
#print axioms compact_stripTransform_bound
#print axioms rieszFold_continuous
#print axioms rieszFold_compact
#print axioms rieszFold_hermitian
#print axioms rieszFold_center_positive
#print axioms real_even_center_transform
#print axioms selfConvolution_center_positive
#print axioms sechTest_continuous
#print axioms sechTest_compact
#print axioms sechTest_hermitian
#print axioms concrete_compact_riesz_strip_positive
#print axioms stripTransform_tilt_fourier
#print axioms schwartz_fourier_norm_le
#print axioms schwartz_fourier_deriv_decay
#print axioms stripTransform_deriv_decay
#print axioms tilt_deriv_formula
#print axioms derivative_support_bound
#print axioms tilted_derivative_energy
#print axioms stripTransform_uniform_deriv_decay
#print axioms smoothPowers_strip_decay
#print axioms prime_log_integer_independent
#print axioms log_integer_frequency_finite
#print axioms log_integer_isolation
#print axioms finite_log_integer_isolation

```

## NativeDedekindXi.lean

```lean
import GaussianModel.Foundations.Hecke.LFunctions.Continuation
import NativeEuler
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
open NumberField Complex Filter ComplexConjugate
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

/-- The native completed trivial Hecke L-function has precisely the ordinary
    pole-clearing factor s(s-1), with no artificial shift. -/
theorem actual_dedekind_xi_exists (K : Type) [Field K] [NumberField K] :
    ∃ ξ : ℂ → ℂ, (1 : Hecke K).IsXi 1 0 ξ := by
  have hp : (1:Hecke K).Primitive := primitive_of_top (1:Hecke K) (by simp)
  obtain ⟨m,τ,ξ,hξ⟩ := (1:Hecke K).exists_xi hp
  obtain ⟨E,hE,_⟩ := hξ.exists_E
  have h := hE.isPower_iff.mp (isPower_one (K := K))
  have ht : τ = 0 := by
    have he := congrArg Complex.im h.2
    simp at he
    exact he.symm
  exact ⟨ξ, h.1 ▸ ht ▸ hξ⟩

theorem actual_dedekind_xi_ordinary (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : 1 < s.re) :
    ξ s = s*(s-1)*((1:Hecke K).factor s * dedekindZeta K s) := by
  rw [hξ.eq hs, one_series hs]
  simp

theorem actual_dedekind_xi_nonzero_right (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : 1 < s.re) : ξ s ≠ 0 := by
  rw [hξ.eq hs, (1:Hecke K).series_eq_exp hs]
  simp only [ofReal_zero, zero_mul, sub_zero,pow_one]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ((1:Hecke K).factor_ne_zero (by linarith)) (exp_ne_zero _))
  · intro h; rw [h] at hs; norm_num at hs
  · intro h; have hh := sub_eq_zero.mp h; rw [hh] at hs; simp at hs

/-- The actual pole-cleared Dedekind function is entire and every zero is
    confined to the closed critical strip, without invoking RH. -/
theorem actual_dedekind_xi_zero_strip (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : ξ s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  have hR : s.re ≤ 1 := le_of_not_gt (fun hr => actual_dedekind_xi_nonzero_right K ξ hξ s hr hs)
  obtain ⟨ε,hε⟩ := hξ.symm
  have he : ε ≠ 0 := by
    intro hz
    have h2 := hε (2:ℂ)
    rw [hz,zero_mul] at h2
    exact actual_dedekind_xi_nonzero_right K ξ hξ (2:ℂ) (by norm_num) h2
  constructor
  · by_contra! hn
    have hrr : 1 < (1-conj s).re := by simp [Complex.sub_re]; linarith
    have hz := hε s
    rw [hs] at hz
    have hzero := (mul_eq_zero.mp hz.symm).resolve_left he
    exact actual_dedekind_xi_nonzero_right K ξ hξ (1-conj s) hrr (by simpa using hzero)
  · exact hR

/-- The actual completed function is nonzero on both strip boundaries,
    using GLN's proved pole-cleared nonvanishing theorem, not RH. -/
theorem actual_dedekind_xi_nonzero_closed_right (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : 1 ≤ s.re) : ξ s ≠ 0 := by
  obtain ⟨E,hE,he⟩ := hξ.exists_E
  intro hz
  have hh := he s
  rw [hz,zero_div] at hh
  simp only [ofReal_zero,zero_mul,sub_zero,pow_one] at hh
  have hs0 : s ≠ 0 := by
    intro heq
    rw [heq] at hs
    norm_num at hs
  exact (hE.ne_zero hs) ((mul_eq_zero.mp hh).resolve_left hs0)

theorem actual_dedekind_xi_zero_strict_strip (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : ξ s = 0) : 0 < s.re ∧ s.re < 1 := by
  have hR : s.re < 1 := lt_of_not_ge (fun hr => actual_dedekind_xi_nonzero_closed_right K ξ hξ s hr hs)
  obtain ⟨ε,hε⟩ := hξ.symm
  have he : ε ≠ 0 := by
    intro hz
    have h2 := hε (2:ℂ)
    rw [hz,zero_mul] at h2
    exact actual_dedekind_xi_nonzero_closed_right K ξ hξ (2:ℂ) (by norm_num) h2
  constructor
  · by_contra! hn
    have hrr : 1 ≤ (1-conj s).re := by simp [Complex.sub_re]; linarith
    have hz := hε s
    rw [hs] at hz
    have hzero := (mul_eq_zero.mp hz.symm).resolve_left he
    exact actual_dedekind_xi_nonzero_closed_right K ξ hξ (1-conj s) hrr (by simpa using hzero)
  · exact hR

#print axioms actual_dedekind_xi_nonzero_closed_right
#print axioms actual_dedekind_xi_zero_strict_strip
#print axioms actual_dedekind_xi_exists
#print axioms actual_dedekind_xi_ordinary
#print axioms actual_dedekind_xi_nonzero_right
#print axioms actual_dedekind_xi_zero_strip
end Nightfall.V21.Dedekind

```
