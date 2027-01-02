# NIGHTFALL v21 — native gamma, sinc and archimedean certificates
Date: 2027-01-02 UTC. Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, GLN 9924a353b78b2920c20fdf585ae0e302d6206451. AI-assisted formalization; not a claim of world priority.

Six additive modules, 15 named endpoint audits, each compiled and separately replayed using the native leanchecker (exit 0). This brings the previously archived 192 endpoints to 207. These are actual analytic identities, not free scalar assumptions: exact digamma cancellation, Gamma growth, sinc averaging, positivity and Plancherel energy, Gamma-real logarithmic derivative, and the native trivial-Hecke conductor and Gamma-real product. The global contour explicit formula and original short-window theorem still require further proof. No RH hypothesis is used here.

## Source and receipts

### DedekindGammaCancellation (3 named endpoints)

Source SHA-256: b095d203dd8bef20a20fabbb2cc334b1593e43347ace234e030ca809265d48d2. Leanchecker exit 0.

```lean
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Complex ComplexConjugate
namespace Nightfall.V21.Native

/-- Conjugation of the genuine digamma function on the open right half-plane. -/
theorem digamma_conj_right (z : ℂ) (hz : 0 < z.re) :
    Complex.digamma (conj z) = conj (Complex.digamma z) := by
  have hdiff : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have he := congrArg Complex.re hn
    simp at he
    linarith
  have hh := hdiff.hasDerivAt.conj_conj
  have hf : (conj ∘ Complex.Gamma ∘ conj) = Complex.Gamma := by
    funext t
    simp [Function.comp_def,Complex.Gamma_conj]
  rw [hf] at hh
  unfold Complex.digamma
  rw [logDeriv_apply,logDeriv_apply,hh.deriv,Complex.Gamma_conj,map_div₀]

/-- Exact real cotangent on the vertical line through π/4. -/
theorem cot_pi_quarter_real (t : ℝ) :
    (Complex.cot (((Real.pi/4:ℝ):ℂ)+(t:ℂ)*Complex.I)).re = 1/Real.cosh (2*t) := by
  rw [Complex.cot_eq_cos_div_sin,Complex.cos_add_mul_I,Complex.sin_add_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
      Real.cos_pi_div_four,Real.sin_pi_div_four,Complex.div_re,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  have h2 : (Real.sqrt 2/2)^2 = (1/2:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hc := Real.cosh_sq_sub_sinh_sq t
  have hp := Real.cosh_pos (2*t)
  have hcos := Real.cosh_two_mul (x := t)
  have he1 : (Real.sqrt 2 / 2 * Real.cosh t) * (Real.sqrt 2 / 2 * Real.cosh t) +
      (0 - Real.sqrt 2 / 2 * Real.sinh t) * (Real.sqrt 2 / 2 * Real.sinh t) = 1/2 := by
    calc
      _ = (Real.sqrt 2/2)^2*(Real.cosh t^2-Real.sinh t^2) := by ring
      _ = _ := by rw [h2,hc]; ring
  have he2 : (Real.sqrt 2/2*Real.cosh t)^2+(Real.sqrt 2/2*Real.sinh t)^2 =
      Real.cosh (2*t)/2 := by
    calc
      _ = (Real.sqrt 2/2)^2*(Real.cosh t^2+Real.sinh t^2) := by ring
      _ = _ := by rw [h2,← hcos]; ring
  rw [← add_div,he1,← pow_two,← pow_two,he2]
  field_simp

/-- Exact equal-degree archimedean cancellation: the twice-real logarithmic
    derivative shift in the completed real gamma factor is the explicit
    exponentially decaying π sech(πy). -/
theorem digamma_quarter_shift (y : ℝ) :
    (Complex.digamma ((3/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I)).re -
      (Complex.digamma ((1/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I)).re =
        Real.pi/Real.cosh (Real.pi*y) := by
  let z : ℂ := (1/4:ℂ)-((y/2:ℝ):ℂ)*Complex.I
  have hz : z.re = 1/4 := by simp [z,Complex.mul_re] <;> norm_num
  have hn (n : ℤ) : z ≠ n := by
    intro he
    have h := congrArg Complex.re he
    rw [hz] at h
    simp at h
    have hh : (4*n:ℤ) = 1 := by exact_mod_cast (show (4:ℝ)*(n:ℝ)=1 by linarith)
    omega
  have href := congrArg Complex.re (Complex.digamma_one_sub hn)
  have hzconj : conj z = (1/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I := by
    unfold z
    simp [map_sub,map_mul,map_div₀,map_ofNat]
  have h1 : 1-z = (3/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I := by dsimp [z]; ring
  have he : ((Real.pi:ℂ)*z) = (((Real.pi/4:ℝ):ℂ)+((-Real.pi*y/2:ℝ):ℂ)*Complex.I) := by
    dsimp [z]; push_cast; ring
  rw [h1,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    he,cot_pi_quarter_real] at href
  have hc := congrArg Complex.re (digamma_conj_right z (by rw [hz]; norm_num))
  rw [hzconj,Complex.conj_re] at hc
  have hh : (2:ℝ)*(-Real.pi*y/2) = -(Real.pi*y) := by ring
  rw [hh,Real.cosh_neg] at href
  rw [← hc] at href
  simp only [div_eq_mul_inv,one_mul] at href ⊢
  linarith

#print axioms digamma_conj_right
#print axioms cot_pi_quarter_real
#print axioms digamma_quarter_shift
end Nightfall.V21.Native

```

### GammaGlobalGrowth (1 named endpoints)

Source SHA-256: dd9d43764be896108c18cd1690a3d07f599aaaa4167bed4e3328350a3bfcf68d. Leanchecker exit 0.

```lean
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set
namespace Nightfall.V21.Native

/-- Elementary global order-one Gamma bound on the real axis, using
    monotonicity above two and a ceiling factorial. -/
theorem realGamma_order_bound (x : ℝ) (hx : 2 ≤ x) :
    Real.Gamma x ≤ Real.exp ((x+1)*Real.log (x+1)) := by
  let n : ℕ := ⌈x⌉₊
  have hn : x ≤ (n:ℝ) := Nat.le_ceil x
  have hn' : (n:ℝ) ≤ x+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
  have hN : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ Real.Gamma ((n:ℝ)+1) := Real.Gamma_strictMonoOn_Ici.monotoneOn (show x ∈ Ici (2:ℝ) from hx) (show (n:ℝ)+1 ∈ Ici (2:ℝ) from by change 2 ≤ (n:ℝ)+1; linarith) (by linarith)
    _ = (n.factorial:ℝ) := Real.Gamma_nat_eq_factorial n
    _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ = Real.exp ((n:ℝ)*Real.log n) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos hN]
      ring_nf
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul hn' (Real.log_le_log hN hn') (Real.log_nonneg (by linarith)) (by linarith)

#print axioms realGamma_order_bound
end Nightfall.V21.Native

```

### ActualSincAverage (2 named endpoints)

Source SHA-256: 9872a95698ec23dc8871b7fdc8bd3dcb8d6822757ad40d82c5790306ea1402f0. Leanchecker exit 0.

```lean
import EntireCompactTransform
import ConcreteRiesz
import TiltDecay

noncomputable section
open Set MeasureTheory intervalIntegral Filter
open scoped Topology FourierTransform SchwartzMap
namespace Nightfall.V21.Native

def sincTest (g : ℝ → ℂ) (V : ℝ) : ℝ → ℂ :=
  fun t => g t * (Real.sinc (V*t):ℂ)

/-- Exact averaging of the actual bilateral transform of a sinc-modulated
    compact test over the frequency interval. -/
theorem sinc_stripTransform_average (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (V : ℝ) (hV : 0 < V) (w : ℂ) :
    stripTransform (sincTest g V) w =
      (↑(1/(2*V):ℝ):ℂ) *
        ∫ u : ℝ in -V..V, stripTransform g (w+(u:ℂ)*Complex.I) := by
  let ν := volume.restrict (Ioc (-V) V)
  letI : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact (measure_Ioc_lt_top (μ := volume)).trans_le le_rfl⟩
  let F : ℝ × ℝ → ℂ := fun p => g p.1 * Complex.exp ((w+(p.2:ℂ)*Complex.I)*(p.1:ℂ))
  have hC : Continuous F := by dsimp [F]; fun_prop
  have hi : Integrable F (volume.prod ν) := by
    apply ((compact_transform_integrable g hg hc w).norm.comp_fst ν).mono' hC.aestronglyMeasurable
    refine ae_of_all _ (fun p => ?_)
    change ‖g p.1 * Complex.exp ((w+(p.2:ℂ)*Complex.I)*(p.1:ℂ))‖ ≤
      ‖g p.1 * Complex.exp (w*(p.1:ℂ))‖
    simp [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.add_re]
  rw [intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
  change stripTransform (sincTest g V) w = _ * ∫ u, (∫ t, F (t,u)) ∂ν
  have hi' : Integrable (Function.uncurry (fun u t => F (t,u))) (ν.prod volume) := hi.swap
  rw [integral_integral_swap (f := fun u t => F (t,u)) hi', ← MeasureTheory.integral_const_mul]
  unfold stripTransform sincTest
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  have hh (u : ℝ) : F (t,u) =
    (g t*Complex.exp (w*(t:ℂ)))*Complex.exp ((u:ℂ)*(t:ℂ)*Complex.I) := by
    unfold F
    rw [show (w+(u:ℂ)*Complex.I)*(t:ℂ) =
        w*(t:ℂ)+(u:ℂ)*(t:ℂ)*Complex.I by ring,Complex.exp_add]
    ring
  simp_rw [hh]
  rw [MeasureTheory.integral_const_mul]
  rw [← intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
  calc
    _ = (g t*Complex.exp (w*(t:ℂ))) *
        ((↑(1/(2*V):ℝ):ℂ) * ∫ u : ℝ in -V..V, Complex.exp ((u:ℂ)*(t:ℂ)*Complex.I)) := by
          rw [sinc_average_identity V t hV]; ring
    _ = _ := by ring

/-- Midline Fourier average of a nonnegative spectral transform remains
    nonnegative, using the exact sinc average, not a sampling premise. -/
theorem sinc_center_positive (g : ℝ → ℂ) (hg : Continuous g)
    (hc : HasCompactSupport g) (V : ℝ) (hV : 0 < V) (y : ℝ)
    (hp : ∀ y : ℝ, 0 ≤ (stripTransform g ((y:ℂ)*Complex.I)).re) :
    0 ≤ (stripTransform (sincTest g V) ((y:ℂ)*Complex.I)).re := by
  rw [sinc_stripTransform_average g hg hc V hV, Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_nonneg (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
  have hint : IntegrableOn (fun u : ℝ => stripTransform g ((y:ℂ)*Complex.I+(u:ℂ)*Complex.I)) (Ioc (-V) V) := by
    have hh : Continuous (fun u : ℝ => stripTransform g ((y:ℂ)*Complex.I+(u:ℂ)*Complex.I)) :=
      (compact_stripTransform_entire g hg hc).continuous.comp (by fun_prop)
    exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  change 0 ≤ Complex.reCLM (∫ u in Ioc (-V) V, stripTransform g ((y:ℂ)*Complex.I+(u:ℂ)*Complex.I))
  rw [← Complex.reCLM.integral_comp_comm hint]
  apply MeasureTheory.integral_nonneg
  intro u
  change 0 ≤ (stripTransform g ((y:ℂ)*Complex.I+(u:ℂ)*Complex.I)).re
  rw [← add_mul,← Complex.ofReal_add]
  exact hp (y+u)

#print axioms sinc_stripTransform_average
#print axioms sinc_center_positive
end Nightfall.V21.Native

```

### ActualSincBound (3 named endpoints)

Source SHA-256: dcb13c88de52cae7fb917fbf44062be3e689194bff7216ad252b3a2ed1f7d707. Leanchecker exit 0.

```lean
import ActualSincAverage
import SmoothLaplace

noncomputable section
open Set MeasureTheory
open scoped FourierTransform Convolution SchwartzMap
namespace Nightfall.V21.Native

/-- Exact integral energy of a tilted Schwartz self-convolution on a
    vertical line, with the standard 2π normalization restored. -/
theorem selfConv_strip_L1 (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g:ℝ → ℂ))
    (a : ℝ) :
    (∫ y : ℝ, ‖stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g)
                ((a:ℂ)+(y:ℂ)*Complex.I)‖) =
      (2*Real.pi)*(∫ t : ℝ, ‖tiltSchwartz g hg (a:ℂ) t‖^2) := by
  let G := tiltSchwartz g hg (a:ℂ)
  have he (y : ℝ) :
      ‖stripTransform (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g)
        ((a:ℂ)+(y:ℂ)*Complex.I)‖ = ‖𝓕 (G:ℝ→ℂ) (-y/(2*Real.pi))‖^2 := by
    rw [stripTransform_convolution _ _ hg hg,stripTransform_tilt_fourier g hg a y,norm_mul,pow_two]
  simp_rw [he]
  have hscale : (fun y : ℝ => ‖𝓕 (G:ℝ→ℂ) (-y/(2*Real.pi))‖^2) =
      (fun y : ℝ => (fun u : ℝ => ‖𝓕 (G:ℝ→ℂ) u‖^2) ((-(2*Real.pi)⁻¹)*y)) := by
    funext y; congr 2; ring
  rw [hscale,Measure.integral_comp_mul_left (fun u : ℝ => ‖𝓕 (G:ℝ→ℂ) u‖^2) (-(2*Real.pi)⁻¹)]
  simp [abs_of_pos Real.pi_pos,abs_mul,Real.pi_pos.ne',← SchwartzMap.fourier_coe,SchwartzMap.integral_norm_sq_fourier]
  ring

/-- The literal self-convolution's center equals the positive L2 mass
    when the seed is real and even. -/
theorem real_even_selfConv_center (g : 𝓢(ℝ,ℂ))
    (he : ∀ t, g (-t) = g t) (hr : ∀ t, (g t).im = 0) :
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) g g 0 =
      ((∫ t : ℝ, ‖g t‖^2):ℝ) := by
  rw [SchwartzMap.convolution_apply]
  simp only [MeasureTheory.convolution, ContinuousLinearMap.mul_apply', zero_sub,he]
  change (∫ t : ℝ, g t*g t) = Complex.ofRealCLM (∫ t : ℝ, ‖g t‖^2)
  rw [← Complex.ofRealCLM.integral_comp_comm ((g.memLp 2 volume).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [] with t
  have hh : g t = ((g t).re:ℂ) := by apply Complex.ext <;> simp [hr]
  rw [hh, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofRealCLM_apply,Complex.ofReal_pow,pow_two]

theorem selfConv_energy_pos (g : 𝓢(ℝ,ℂ)) (hg : (∫ t : ℝ, g t) ≠ 0) :
    0 < ∫ t : ℝ, ‖g t‖^2 := by
  by_contra! hh
  have hzero : (∫ t : ℝ, ‖g t‖^2) = 0 :=
    le_antisymm hh (integral_nonneg fun t => sq_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg ‖g t‖)
    ((g.memLp 2 volume).integrable_norm_pow (by decide))).mp hzero
  apply hg
  have he : g =ᵐ[volume] (fun _ => (0:ℂ)) := by
    filter_upwards [hAE] with t ht
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp ht)
  rw [integral_congr_ae he,integral_zero]

#print axioms selfConv_strip_L1
#print axioms real_even_selfConv_center
#print axioms selfConv_energy_pos
end Nightfall.V21.Native

```

### GammaRLogDerivative (3 named endpoints)

Source SHA-256: 89df76aa11fef3d1c6dc05dcdc62f01151fbed13345936eca5f2a4643ffb5910. Leanchecker exit 0.

```lean
import DedekindGammaCancellation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

open Complex
namespace Nightfall.V21.Native

theorem gammaR_logDeriv (s : ℂ) (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log Real.pi : ℂ)/2 + digamma (s/2)/2 := by
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn (m : ℕ) : s/2 ≠ -(m:ℂ) := by
    intro h
    have he := congrArg Complex.re h
    rw [show (2:ℂ) = (2:ℝ) by norm_num,Complex.div_ofReal_re] at he
    simp at he
    linarith
  have hd := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (.inl hπ)
  have hdn : HasDerivAt (fun x : ℂ => (Real.pi:ℂ)^(-x/2))
      ((Real.pi:ℂ)^(-s/2)*log (Real.pi:ℂ)*(-1/2)) s := by simpa using hd
  have hd' := (hasDerivAt_id' s).div_const 2
  have hz : (Real.pi:ℂ)^(-s/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hπ)
  rw [funext Gammaℝ_def,logDeriv_fun_mul (f := fun x : ℂ => (Real.pi:ℂ)^(-x/2)) (g := fun x : ℂ => Gamma (x/2)) s hz (Gamma_ne_zero hn)
    hd.differentiableAt ((differentiableAt_Gamma _ hn).comp s hd'.differentiableAt),
    hd'.logDeriv_Gamma hn,logDeriv_apply,hdn.deriv]
  rw [← Complex.ofReal_log Real.pi_pos.le]
  field_simp

theorem gammaR_shift_logDeriv (s : ℂ) (hs : 0 < s.re) :
    logDeriv (fun z : ℂ => Gammaℝ (z+1)) s = logDeriv Gammaℝ (s+1) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hd : DifferentiableAt ℂ Gammaℝ (s+1) := by
    have hn (m : ℕ) : (s+1)/2 ≠ -(m:ℂ) := by
      intro h; have he := congrArg Complex.re h
      rw [show (2:ℂ) = (2:ℝ) by norm_num,Complex.div_ofReal_re] at he
      simp at he; linarith
    rw [funext Gammaℝ_def]
    exact (((hasDerivAt_id' (s+1)).neg.div_const 2).const_cpow (.inl hπ)).differentiableAt.mul
      ((differentiableAt_Gamma _ hn).comp (s+1) ((hasDerivAt_id' (s+1)).div_const 2).differentiableAt)
  rw [show (fun z : ℂ => Gammaℝ (z+1)) = Gammaℝ ∘ (fun z => z+1) from rfl,
    logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z+1) (x := s) hd (by fun_prop),
    ((hasDerivAt_id' s).add_const 1).deriv]
  ring

/-- Literal gamma factor derivative difference on the central line. -/
theorem gammaR_shift_central_difference (y : ℝ) :
    2*((logDeriv Gammaℝ ((1/2:ℂ)+1+(y:ℂ)*Complex.I)).re -
      (logDeriv Gammaℝ ((1/2:ℂ)+(y:ℂ)*Complex.I)).re) =
      Real.pi/Real.cosh (Real.pi*y) := by
  have h1 : 0 < (((1/2:ℂ)+1+(y:ℂ)*Complex.I)).re := by simp [Complex.mul_re] <;> norm_num
  have h2 : 0 < (((1/2:ℂ)+(y:ℂ)*Complex.I)).re := by simp [Complex.mul_re] <;> norm_num
  rw [gammaR_logDeriv _ h1,gammaR_logDeriv _ h2]
  have ha : ((1/2:ℂ)+1+(y:ℂ)*Complex.I)/2 =
      (3/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hb : ((1/2:ℂ)+(y:ℂ)*Complex.I)/2 =
      (1/4:ℂ)+((y/2:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [ha,hb]
  simp only [Complex.add_re,show (2:ℂ)=(2:ℝ) by norm_num,Complex.div_ofReal_re]
  linarith [digamma_quarter_shift y]

#print axioms gammaR_logDeriv
#print axioms gammaR_shift_logDeriv
#print axioms gammaR_shift_central_difference
end Nightfall.V21.Native

```

### NativeArchFactor (3 named endpoints)

Source SHA-256: f817815a60a64358aa5242c8c8c5f60f91ceb8efe41fbf3cfecdaf2454ee2e18. Leanchecker exit 0.

```lean
import NativeDedekindXi
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

noncomputable section
open NumberField Complex Finset
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped BigOperators Classical
namespace Nightfall.V21.Dedekind

theorem trivial_hecke_shift (K : Type) [Field K] [NumberField K]
    (v : InfinitePlace K) : (1 : Hecke K).shift v = 0 := by
  unfold shift order
  simp

theorem trivial_hecke_gammaAt (K : Type) [Field K] [NumberField K]
    (v : InfinitePlace K) (s : ℂ) :
    (1 : Hecke K).gammaAt v s =
      Gammaℝ s * (if v.IsComplex then Gammaℝ (s+1) else 1) := by
  classical
  unfold gammaAt
  simp only [trivial_hecke_shift, zero_add]
  by_cases h : v.IsReal
  · have hn : ¬v.IsComplex := InfinitePlace.not_isComplex_iff_isReal.mpr h
    rw [h.mult_eq_one, if_neg hn, Finset.prod_range_one]
    simp
  · have hc : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp h
    rw [hc.mult_eq_two, if_pos hc]
    simp [Finset.prod_range_succ]

theorem trivial_hecke_factor (K : Type) [Field K] [NumberField K] (s : ℂ) :
    (1 : Hecke K).factor s =
      exp (Real.log (discr K).natAbs / 2 * s) *
        (Gammaℝ s)^(InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K) *
        (Gammaℝ (s+1))^(InfinitePlace.nrComplexPlaces K) := by
  classical
  unfold factor gamma level
  simp only [one_𝔪, Ideal.absNorm_top, mul_one,trivial_hecke_gammaAt,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,mul_one]
  have hcard : (Finset.univ.filter (fun v : InfinitePlace K => v.IsComplex)).card =
      InfinitePlace.nrComplexPlaces K := by
    exact (Fintype.card_subtype (fun v : InfinitePlace K => v.IsComplex)).symm
  rw [hcard]
  ring

#print axioms trivial_hecke_shift
#print axioms trivial_hecke_gammaAt
#print axioms trivial_hecke_factor
end Nightfall.V21.Dedekind

```
