# NIGHTFALL v21 — native unconditional compact-window explicit formula and local zero count
2027-01-02 UTC. Lean 4.34.1; Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612; GLN 9924a353b78b2920c20fdf585ae0e302d6206451. AI-assisted research. No priority claim.

The actual completed Dedekind Xi on the native GLN definition is now connected to a global contour explicit formula for *every* real, even, smooth compactly supported test, not just autocorrelations. The native theorem uses the normalized square of that Xi, with two pole terms doubled and its actual conductor, signature and Mangoldt coefficients. The ordinary Xi itself also has the unconditional unit-height logarithmic zero count with actual multiplicities, via native pole-cleared polynomial bounds and Mathlib's Jensen inequality. No RH hypothesis appears in either result.

This is a native bridge to the v21 short-window theorem, not yet its end-to-end certification: normalized divisor doubling, concrete shifted test identification, quantitative prime/archimedean/zero-tail estimates and ramified equivalence remain. General automorphic moment hypotheses remain outside this certificate.

## Independent checks
NativeFieldFormula, NativeGeneralFieldFormula, NativeLocalZeroCount, NativeXiLocalCountBridge (final build 7) each passed independent leanchecker replay, exit 0. The general formula's actual analytic dependency cone was adapted locally from latticedefect/unified-field-lean, commit 682fce3d91954471fd53fe5ed27e881efff7a4ec, FieldWeilLevels Hadamard/WindowA/WindowB/ZeroSide/Formula and DedekindFEFormula. Original external proof attribution is retained; the generic contour machinery is not claimed as NIGHTFALL discovery. Compatibility edits on native 4.34.1 are logDeriv_fun_mul/div and finite product monotonicity API updates. Local adaptations extend the zero side to non-autocorrelation tests, establish fourth-power decay and introduce doubled-pole formula assembly. The unchanged external source is not reproduced in this public archive.

25 audited native endpoints across 11 modules (including imported earlier native modules now replayed through the leaf modules). Together with the previous 207, this is 232 named audited endpoints, not 232 claims of novelty. Standard propext, Classical.choice, Quot.sound only. Exact original source of the new NIGHTFALL native bridge modules follows; the external port and native environment are retained in the private development workspace.

## NativeRamifiedDegree (3 audited endpoints)

SHA-256 ec9f41525bcf3024925bee1fe15327fa2993a97af148b23a8c9d93b7f06499d0

```lean
import GaussianModel.Foundations.Motives.Conductors.EulerFactors

noncomputable section
open NumberField IsDedekindDomain GaussianFoundations.Statement
open GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
open GaussianFoundations.Motives.Conductors Finset
open scoped BigOperators
namespace Nightfall.V21.Dedekind

/-- All primes over a rational prime p, including ramification, in the
    actual GLN number-field ideal type. -/
def actualPrimesAbove (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (I := Ideal.span {(p:𝓞 K)}) (by simp [hp.ne_zero])).toFinset

theorem mem_actualPrimesAbove (K : Type) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ actualPrimesAbove K p hp ↔ (p:𝓞 K) ∈ v.asIdeal := by
  simp [actualPrimesAbove]

def actualResidueDegree (K : Type) [Field K] [NumberField K]
    (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℕ := v.asIdeal.absNorm.factorization p

theorem actual_residueDegree_norm (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∈ actualPrimesAbove K p hp) :
    v.asIdeal.absNorm = p^(actualResidueDegree K p v) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf,_⟩ := exists_degree hp v ((mem_actualPrimesAbove K p hp v).mp hv) (ZMod p)
  have he : actualResidueDegree K p v = f := by
    unfold actualResidueDegree
    rw [hf,Nat.factorization_pow_self hp]
  rw [he]
  exact hf

/-- Exact prime-power Mangoldt coefficient as the sum of actual residue
    degrees dividing the exponent, without imposing unramifiedness. This
    extracts the arithmetic half of GLN's EulerFactors argument; the
    character/inertia-orbit identification is a separate step. -/
theorem native_mangoldt_residueDegree (K : Type) [Field K] [NumberField K]
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    (1:Hecke K).mangoldt (p^j) =
      Real.log p * (∑ v ∈ actualPrimesAbove K p hp with actualResidueDegree K p v ∣ j,
        actualResidueDegree K p v : ℕ) := by
  classical
  let T := actualPrimesAbove K p hp
  let f := actualResidueDegree K p
  have norm (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ T) : v.asIdeal.absNorm = p ^ f v :=
    actual_residueDegree_norm K hp v hv
  have above {x} (m : x ∈ powers K (p ^ j)) : x.1 ∈ T ∧ f x.1 * x.2 = j := by
    have e := mem_powers.1 m
    have m' : x.1 ∈ T := (mem_actualPrimesAbove K p hp _).2 (x.1.2.mem_of_pow_mem j (by
      rw [← Nat.cast_pow, ← e, size, Nat.cast_pow]
      exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ x.2.pos))
    exact ⟨m', Nat.pow_right_injective hp.two_le (by simp only [pow_mul, ← norm _ m', ← e, size])⟩
  change _ = (Real.log p : ℂ) * ((∑ v ∈ T with f v ∣ j, f v : ℕ) : ℂ)
  rw [mangoldt_one, Nat.cast_sum, mul_sum]
  refine sum_nbij (·.1) (fun x m => mem_filter.2 ((above m).imp_right (Dvd.intro _)))
    (fun x a y b e => Prod.ext e (PNat.eq ?_)) (fun u m => ?_)
    fun x m => by rw [norm _ (above m).1, Nat.cast_pow, Real.log_pow]; push_cast; ring
  · have a := (above a).2
    have b := (above b).2
    rw [show x.1 = y.1 from e] at a
    exact mul_left_cancel₀ (left_ne_zero_of_mul (a ▸ hj.ne')) (a.trans b.symm)
  · obtain ⟨t,n,rfl⟩ := mem_filter.1 m
    exact ⟨(u,⟨n,Nat.pos_of_mul_pos_left hj⟩),mem_powers.2 (by rw [pow_mul,← norm u t]; rfl),rfl⟩

#print axioms mem_actualPrimesAbove
#print axioms actual_residueDegree_norm
#print axioms native_mangoldt_residueDegree
end Nightfall.V21.Dedekind

```

## NativeXiLogDerivative (1 audited endpoints)

SHA-256 e4e885c3720de5e4a6f25bab32eae973626ab641b155024a77cc73540dca0af8

```lean
import NativeDedekindXi

noncomputable section
open NumberField Complex Filter Topology
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
namespace Nightfall.V21.Dedekind

/-- Exact actual completed-Dedekind logarithmic derivative on the right
    half-plane, identifying the prime term with the real zeta's native
    Mangoldt sequence. This is the right-line integrand of the contour
    explicit formula, before any contour shift. -/
theorem native_xi_logDerivative (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1 : Hecke K).IsXi 1 0 ξ)
    (s : ℂ) (hs : 1 < s.re) :
    logDeriv ξ s = 1/s + 1/(s-1) +
      logDeriv (1:Hecke K).factor s - LSeries (1:Hecke K).mangoldt s := by
  obtain ⟨E,hE,he⟩ := hξ.exists_E
  have hfactor : (1:Hecke K).factor s ≠ 0 := (1:Hecke K).factor_ne_zero (by linarith)
  have hdf : DifferentiableAt ℂ (1:Hecke K).factor s := by
    have h := (1:Hecke K).mild_factor
    convert (h.1.differentiableAt.inv (inv_ne_zero hfactor)) using 1
    funext z; simp
  have hds : s ≠ 0 := by
    intro hh
    rw [hh] at hs
    norm_num at hs
  have hne : E s ≠ 0 := hE.ne_zero hs.le
  have heq : ξ =ᶠ[𝓝 s] (fun z : ℂ => (z*E z)*(1:Hecke K).factor z) := by
    filter_upwards [(isOpen_re 1).mem_nhds hs] with z hz
    change 1 < z.re at hz
    have h := he z
    simp only [ofReal_zero,zero_mul,sub_zero,pow_one] at h
    exact ((eq_div_iff ((1:Hecke K).factor_ne_zero (by linarith))).mp h).symm
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun z => z*E z) (g := (1:Hecke K).factor) s (mul_ne_zero hds hne) hfactor (differentiableAt_id.mul hE.mild.1.differentiableAt) hdf,
    logDeriv_fun_mul (f := fun z => z) (g := E) s hds hne (by fun_prop) hE.mild.1.differentiableAt,
    logDeriv_id', hE.logDeriv_eq hs]
  simp
  ring

#print axioms native_xi_logDerivative
end Nightfall.V21.Dedekind

```

## NativeXiSymmetry (4 audited endpoints)

SHA-256 ea6a214a822fc809ae2c3e4261ba854a6b4478d7cc7adb086223443a3304532c

```lean
import NativeArchFactor
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open NumberField Complex ComplexConjugate Filter Topology Set
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

theorem native_dedekindZeta_conj (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K (conj s) = conj (dedekindZeta K s) := by
  unfold dedekindZeta LSeries
  rw [conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn,LSeries.term]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    rw [map_div₀, map_natCast]
    congr 1
    rw [Complex.cpow_conj _ _ (by rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]; exact Ne.symm Real.pi_ne_zero)]
    simp

theorem native_GammaR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def,Gammaℝ_def,map_mul,← Gamma_conj,map_div₀,map_ofNat]
  congr 1
  have h := Complex.cpow_conj (Real.pi:ℂ) (-s/2) (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Ne.symm Real.pi_ne_zero)
  simpa only [map_neg,map_div₀,map_ofNat, Complex.conj_ofReal] using h

theorem native_xi_conj (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∀ s, ξ (conj s) = conj (ξ s) := by
  have hd : Differentiable ℂ (conj ∘ ξ ∘ conj) := by
    intro z
    simpa using (hξ.entire (conj z)).conj_conj
  have he : ξ =ᶠ[𝓝 (2:ℂ)] (conj ∘ ξ ∘ conj) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
    change 1 < s.re at hs
    change ξ s = conj (ξ (conj s))
    have hsc : 1 < (conj s).re := by simpa using hs
    rw [actual_dedekind_xi_ordinary K ξ hξ s hs,
      actual_dedekind_xi_ordinary K ξ hξ (conj s) hsc,
      trivial_hecke_factor, trivial_hecke_factor,
      native_dedekindZeta_conj, map_mul,map_mul,map_sub,conj_conj,map_one]
    simp only [map_mul,map_pow,← Complex.exp_conj, native_GammaR_conj,
      map_add, map_one, conj_conj, map_div₀, map_ofNat, Complex.conj_ofReal]
    have hshift : conj (Gammaℝ (conj s+1)) = Gammaℝ (s+1) := by
      rw [← native_GammaR_conj]
      simp only [map_add,conj_conj,map_one]
    rw [hshift]
  have hh := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hξ.entire).eq_of_eventuallyEq (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd) he
  intro s
  have h := congrFun hh (conj s)
  simpa [Function.comp_def] using h

/-- Squaring and normalizing the actual native Xi yields exact symmetry
    even if one uses an IsXi witness with an unspecified root number. -/
theorem native_xi_normalized_square (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ Ξ 0 = 1/2 ∧
      (∀ s, Ξ (1-s) = Ξ s) ∧
      (∀ s, Ξ s = 0 ↔ ξ s = 0) := by
  have h0 : ξ 0 ≠ 0 := by
    intro hz
    have h := (actual_dedekind_xi_zero_strict_strip K ξ hξ 0 hz).1
    norm_num at h
  obtain ⟨ε,hε⟩ := hξ.symm
  have hs (s : ℂ) : ξ s = ε*ξ (1-s) := by
    rw [hε s, ← native_xi_conj K ξ hξ]
    simp
  have he : ε*ε = 1 := by
    have h := hs 0
    have h' := hs 1
    simp at h h'
    rw [h'] at h
    exact mul_right_cancel₀ h0 (by rw [mul_assoc,← h]; simp)
  let Ξ := fun s => ξ s^2/(2*ξ 0^2)
  have hden : (2:ℂ)*ξ 0^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  refine ⟨Ξ, by dsimp [Ξ]; exact (hξ.entire.pow 2).div_const _, ?_, ?_, ?_⟩
  · dsimp [Ξ]
    field_simp
  · intro s
    dsimp [Ξ]
    have h := hs (1-s)
    rw [show 1-(1-s)=s by ring] at h
    rw [h,mul_pow]
    rw [pow_two,he,one_mul]
  · intro s
    dsimp [Ξ]
    rw [div_eq_zero_iff,pow_eq_zero_iff (by norm_num)]
    simp [hden]

#print axioms native_dedekindZeta_conj
#print axioms native_GammaR_conj
#print axioms native_xi_conj
#print axioms native_xi_normalized_square
end Nightfall.V21.Dedekind

```

## NativeXiOrderGrowth (3 audited endpoints)

SHA-256 078c058b353e713b3125a15cceacf2e389745503256cb35b00af25a70f555698

```lean
import NativeArchFactor
import GammaGlobalGrowth

noncomputable section
open NumberField Complex Filter Finset
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
open scoped Topology
namespace Nightfall.V21.Dedekind

theorem rlogr_ge_one {r : ℝ} (hr : 2 ≤ r) : 1 ≤ r*Real.log r := by
  have hhalf : 1/2 ≤ Real.log r := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hr
    have h2 := Real.log_two_gt_d9
    linarith
  nlinarith

theorem gammaR_right_order (s : ℂ) (hs : 4 ≤ s.re) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖Gammaℝ (s+(a:ℂ))‖ ≤ Real.exp (‖s‖*Real.log ‖s‖) := by
  let z := s+(a:ℂ)
  let x : ℝ := z.re/2
  have hx : 2 ≤ x := by change 2 ≤ (s.re+a)/2; linarith
  have hr : 4 ≤ ‖s‖ := hs.trans (Complex.re_le_norm _)
  have hxR : x+1 ≤ ‖s‖ := by
    have h := Complex.re_le_norm s
    dsimp [x,z]; simp [Complex.add_re]; linarith
  have hpow : ‖(Real.pi:ℂ)^(-z/2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    rw [Complex.div_ofNat_re,Complex.neg_re]
    have hz : 2 ≤ z.re / 2 := hx
    linarith
  have hG : ‖Gamma (z/2)‖ ≤ Real.Gamma x := by
    rw [show x = (z/2).re by rw [Complex.div_ofNat_re]]
    exact norm_gamma_le (s := z/2) (by rw [Complex.div_ofNat_re]; change 0 < x; linarith)
  change ‖Gammaℝ z‖ ≤ _
  rw [Gammaℝ_def,norm_mul]
  calc
    _ ≤ Real.Gamma x := by
      have h1 := mul_le_mul hpow hG (norm_nonneg _) zero_le_one
      simpa using h1
    _ ≤ Real.exp ((x+1)*Real.log (x+1)) := Nightfall.V21.Native.realGamma_order_bound x hx
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul hxR (Real.log_le_log (by linarith) hxR)
        (Real.log_nonneg (by linarith)) (by linarith)

theorem trivial_hecke_series_right_bound (K : Type) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖(1:Hecke K).series s‖ ≤ Real.exp B := by
  have hs2 : LSeriesSummable ((1:Hecke K).logCoeff) (2:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt (by norm_num))
  let B := ∑' n, ‖LSeries.term ((1:Hecke K).logCoeff) (2:ℂ) n‖
  refine ⟨B,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  intro s hs
  rw [(1:Hecke K).series_eq_exp (by linarith),Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt (by linarith))
  have hnorm := norm_tsum_le_tsum_norm hsum.norm
  exact hnorm.trans (hsum.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs)) hs2.norm)

theorem native_xi_order_right (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 4 ≤ s.re → ‖ξ s‖ ≤ Real.exp (C*(‖s‖*Real.log ‖s‖)) := by
  obtain ⟨B,hB,hseries⟩ := trivial_hecke_series_right_bound K
  let D : ℝ := |Real.log (discr K).natAbs|
  let A : ℕ := InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K
  let J : ℕ := InfinitePlace.nrComplexPlaces K
  refine ⟨2+D+(A:ℝ)+(J:ℝ)+B,by dsimp [D]; positivity,?_⟩
  intro s hs
  let r := ‖s‖
  have hr : 4 ≤ r := hs.trans (Complex.re_le_norm s)
  have hr0 : 0 < r := by linarith
  have hlog : 1/2 ≤ Real.log r := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show 2 ≤ r by linarith)
    have h2 := Real.log_two_gt_d9
    linarith
  have hbase : 1 ≤ r*Real.log r := rlogr_ge_one (by linarith)
  have hpole : ‖s*(s-1)‖ ≤ Real.exp (2*(r*Real.log r)) := by
    rw [norm_mul]
    have hh : ‖s-1‖ ≤ r+1 := by simpa [r] using norm_sub_le s 1
    calc
      _ ≤ r*(r+1) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ ≤ r^3 := by nlinarith [sq_nonneg (r-2)]
      _ = Real.exp ((3:ℝ)*Real.log r) := by rw [← Real.rpow_natCast,Real.rpow_def_of_pos hr0]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg (by linarith : 1 ≤ r)])
  have hcond : ‖exp (Real.log (discr K).natAbs/2*s)‖ ≤ Real.exp (D*(r*Real.log r)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.div_ofNat_re,Complex.ofReal_re,Complex.div_ofNat_im,
      Complex.ofReal_im,zero_div,zero_mul,sub_zero]
    have hD : 0 ≤ D := abs_nonneg _
    have hD' : Real.log (discr K).natAbs ≤ D := le_abs_self _
    have h1 : Real.log (discr K).natAbs/2*s.re ≤ D/2*r :=
      mul_le_mul (by linarith) (Complex.re_le_norm s) (by linarith) (by positivity)
    exact h1.trans (by
      have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ r by positivity)
      have h2 := mul_le_mul_of_nonneg_left h hD
      nlinarith only [h2])
  have hga : ‖Gammaℝ s‖ ≤ Real.exp (r*Real.log r) := by simpa [r] using gammaR_right_order s hs 0 (by norm_num) (by norm_num)
  have hgb : ‖Gammaℝ (s+1)‖ ≤ Real.exp (r*Real.log r) := by simpa [r] using gammaR_right_order s hs 1 (by norm_num) (by norm_num)
  have hsa : ‖(1:Hecke K).series s‖ ≤ Real.exp (B*(r*Real.log r)) :=
    (hseries s (by linarith)).trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hB hbase))
  rw [hξ.eq (by linarith),trivial_hecke_factor]
  simp only [ofReal_zero,zero_mul,sub_zero,pow_one,norm_mul,norm_pow]
  rw [← norm_mul s (s-1)]
  change ‖s*(s-1)‖ * ((‖exp (Real.log (discr K).natAbs/2*s)‖ * ‖Gammaℝ s‖^A) *
    ‖Gammaℝ (s+1)‖^J * ‖(1:Hecke K).series s‖) ≤ _
  calc
    _ ≤ Real.exp (2*(r*Real.log r)) *
        ((Real.exp (D*(r*Real.log r))*(Real.exp (r*Real.log r))^A) *
          (Real.exp (r*Real.log r))^J*Real.exp (B*(r*Real.log r))) := by
      gcongr
    _ = _ := by
      simp_rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1; ring

#print axioms gammaR_right_order
#print axioms trivial_hecke_series_right_bound
#print axioms native_xi_order_right
end Nightfall.V21.Dedekind

```

## NativeXiGlobalOrder (1 audited endpoints)

SHA-256 8a943a1615677646c028311be1ad986e324e4a4b8313bd1d5a88ea84814a0ba8

```lean
import NativeXiOrderGrowth
import NativeXiSymmetry

noncomputable section
open NumberField Complex ComplexConjugate Filter
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

theorem native_xi_order_global (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖ξ s‖ ≤ Real.exp (C*‖s‖*Real.log ‖s‖) := by
  obtain ⟨C,hC,hR⟩ := native_xi_order_right K ξ hξ
  obtain ⟨M,hM⟩ := hξ.growth 4
  obtain ⟨ε,hε⟩ := hξ.symm
  have h0 : ξ 0 ≠ 0 := by
    intro hz
    have h := (actual_dedekind_xi_zero_strict_strip K ξ hξ 0 hz).1
    norm_num at h
  have hεnorm : ‖ε‖ = 1 := by
    have hh (s : ℂ) : ‖ξ s‖ = ‖ε‖*‖ξ (1-conj s)‖ := by rw [hε s,norm_mul,norm_conj]
    have h1 := hh 0
    have h2 := hh 1
    simp at h1 h2
    rw [h2] at h1
    have h3 := norm_pos_iff.mpr h0
    have h4 : ‖ε‖*‖ε‖ = 1 := by
      apply mul_right_cancel₀ (ne_of_gt h3)
      rw [mul_assoc,← h1,one_mul]
    nlinarith [norm_nonneg ε]
  refine ⟨3*C+|M|+5,by positivity,?_⟩
  intro s hs
  let r := ‖s‖
  have hr : 2 ≤ r := hs
  have hr0 : 0 < r := by linarith
  have hl : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hrl : 1 ≤ r*Real.log r := rlogr_ge_one hr
  by_cases hright : 4 ≤ s.re
  · exact (hR s hright).trans (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (show C ≤ 3*C+|M|+5 by linarith [abs_nonneg M]) (show 0 ≤ r*Real.log r by positivity)
      simpa [r,mul_assoc] using h))
  by_cases hleft : s.re ≤ -3
  · let w := 1-conj s
    have hw : 4 ≤ w.re := by change 4 ≤ 1-s.re; linarith
    have hrw : 4 ≤ ‖w‖ := hw.trans (Complex.re_le_norm _)
    have hrup : ‖w‖ ≤ (3/2:ℝ)*r := by
      have h := norm_sub_le (1:ℂ) (conj s)
      rw [norm_one,norm_conj] at h
      change ‖w‖ ≤ _
      exact h.trans (by dsimp [r]; linarith)
    have hlogw : Real.log ‖w‖ ≤ 2*Real.log r := by
      have hsq : ‖w‖ ≤ r^2 := hrup.trans (by nlinarith [sq_nonneg (r-2)])
      calc
        _ ≤ Real.log (r^2) := Real.log_le_log (by linarith) hsq
        _ = _ := by rw [Real.log_pow]; norm_num
    rw [hε s,norm_mul,norm_conj,hεnorm,one_mul]
    apply (hR w hw).trans
    apply Real.exp_le_exp.mpr
    have hprod := mul_le_mul hrup hlogw (Real.log_nonneg (by linarith)) (by positivity : 0 ≤ (3/2:ℝ)*r)
    have hCprod := mul_le_mul_of_nonneg_left hprod hC
    have hcoef := mul_le_mul_of_nonneg_right (show 3*C ≤ 3*C+|M|+5 by linarith [abs_nonneg M]) (show 0 ≤ r*Real.log r by positivity)
    calc
      _ ≤ 3*C*(r*Real.log r) := by dsimp [w] at *; nlinarith only [hCprod]
      _ ≤ _ := by simpa [r,mul_assoc] using hcoef
  have hstrip : |s.re| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := hM s hstrip
  simp only [ofReal_zero,zero_mul,sub_zero] at h
  have hb : M*(1+r)^2 ≤ |M| * r^4 := by
    apply (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _)).trans
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r-2),mul_self_le_mul_self (by linarith : 0 ≤ 1+r) (show 1+r ≤ r^2 by nlinarith [sq_nonneg (r-2)])]) (abs_nonneg M)
  have hpow : r^4 = Real.exp (4*Real.log r) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hr0]; norm_num; ring
  have hmexp : |M| ≤ Real.exp |M| := (Real.add_one_le_exp _).trans' (by linarith)
  refine h.trans (hb.trans ?_)
  rw [hpow]
  apply (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 := mul_le_mul_of_nonneg_left hrl (abs_nonneg M)
  have h3 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 5*r by linarith) hl
  have h4 : 0 ≤ 3*C*(r*Real.log r) := by positivity
  dsimp [r] at *
  nlinarith only [h2,h3,h4]

#print axioms native_xi_order_global
end Nightfall.V21.Dedekind

```

## NativeXiNormalized (2 audited endpoints)

SHA-256 f575d98ceb296f27a650958011be815b9a68789b14e4aa12e043edd9ffcae78f

```lean
import NativeXiGlobalOrder
import Vendor.Whole.Dec24.FieldWeilLevels.Hadamard

noncomputable section
open NumberField Complex ComplexConjugate
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.FieldWeilLevels.Xi
namespace Nightfall.V21.Dedekind

def normalizedNativeXi (ξ : ℂ → ℂ) : ℂ → ℂ := fun s => ξ s^2/(2*ξ 0^2)

theorem native_xi_nonzero_zero (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) : ξ 0 ≠ 0 := by
  intro hz
  have h := (actual_dedekind_xi_zero_strict_strip K ξ hξ 0 hz).1
  norm_num at h

theorem normalizedNativeXi_zeros (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) (s : ℂ) :
    normalizedNativeXi ξ s = 0 ↔ ξ s = 0 := by
  have h0 := native_xi_nonzero_zero K ξ hξ
  have hden : (2:ℂ)*ξ 0^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  simp [normalizedNativeXi, div_eq_zero_iff, hden, pow_eq_zero_iff]

theorem normalizedNativeXi_zeroData (K : Type) [Field K] [NumberField K]
    (ξ : ℂ → ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ZeroData (normalizedNativeXi ξ) := by
  have h0 := native_xi_nonzero_zero K ξ hξ
  have hden : (2:ℂ)*ξ 0^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  obtain ⟨ε,hε⟩ := hξ.symm
  have hs (s : ℂ) : ξ s = ε*ξ (1-s) := by
    rw [hε s, ← native_xi_conj K ξ hξ]
    simp
  have he : ε*ε = 1 := by
    have h := hs 0
    have h' := hs 1
    simp at h h'
    rw [h'] at h
    exact mul_right_cancel₀ h0 (by rw [mul_assoc,← h]; simp)
  refine ⟨by unfold normalizedNativeXi; exact (hξ.entire.pow 2).div_const _, ?_, ?_, ?_, ?_⟩
  · unfold normalizedNativeXi
    field_simp
  · intro s
    unfold normalizedNativeXi
    have h := hs (1-s)
    rw [show 1-(1-s)=s by ring] at h
    rw [h,mul_pow,pow_two ε,he,one_mul]
  · intro s hz
    exact actual_dedekind_xi_zero_strict_strip K ξ hξ s ((normalizedNativeXi_zeros K ξ hξ s).mp hz)
  · obtain ⟨C,hC,hgrowth⟩ := native_xi_order_global K ξ hξ
    let D : ℝ := ‖(2:ℂ)*ξ 0^2‖⁻¹
    refine ⟨2*C+D+1,by positivity,?_⟩
    intro s hnorm
    have hD : 0 ≤ D := by positivity
    have hl : 1 ≤ ‖s‖*Real.log ‖s‖ := rlogr_ge_one hnorm
    have hDexp : D ≤ Real.exp D := (Real.add_one_le_exp D).trans' (by linarith)
    calc
      ‖normalizedNativeXi ξ s‖ = D*‖ξ s‖^2 := by
        unfold normalizedNativeXi D
        rw [norm_div,norm_pow,div_eq_mul_inv,mul_comm]
      _ ≤ Real.exp D*(Real.exp (C*‖s‖*Real.log ‖s‖))^2 := by
        gcongr
        exact hgrowth s hnorm
      _ = Real.exp (D+2*(C*‖s‖*Real.log ‖s‖)) := by
        rw [pow_two,← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ D+1 by positivity)
        nlinarith only [h])
#print axioms normalizedNativeXi_zeros
#print axioms normalizedNativeXi_zeroData
end Nightfall.V21.Dedekind

```

## NativeArchLogDeriv (3 audited endpoints)

SHA-256 51ab58bdf2deb95c417434605b0faa6140abd2720cb2146fec6d0030fb95a095

```lean
import NativeArchFactor
import NativeXiLogDerivative
import NativeRamifiedDegree
import GammaRLogDerivative

noncomputable section
open NumberField Complex Filter
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open GaussianFoundations.Motives.Conductors GaussianFoundations.HeckeCharacters₂
open scoped ArithmeticFunction
namespace Nightfall.V21.Dedekind

theorem gammaR_differentiableAt_right (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn (m : ℕ) : s/2 ≠ -(m:ℂ) := by
    intro h
    have he := congrArg Complex.re h
    rw [show (2:ℂ)=(2:ℝ) by norm_num,Complex.div_ofReal_re] at he
    simp at he
    linarith
  rw [funext Gammaℝ_def]
  exact (((hasDerivAt_id' s).neg.div_const 2).const_cpow (.inl hπ)).differentiableAt.mul
    ((differentiableAt_Gamma _ hn).comp s ((hasDerivAt_id' s).div_const 2).differentiableAt)

theorem native_arch_logDeriv (K : Type) [Field K] [NumberField K] (s : ℂ) (hs : 0 < s.re) :
    logDeriv (1:Hecke K).factor s =
      (Real.log (discr K).natAbs / 2 : ℝ) +
        ((InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K : ℕ):ℂ) * logDeriv Gammaℝ s +
        (InfinitePlace.nrComplexPlaces K:ℂ) * logDeriv Gammaℝ (s+1) := by
  let A := InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K
  let B := InfinitePlace.nrComplexPlaces K
  let κ : ℂ := Real.log (discr K).natAbs / 2
  let f : ℂ→ℂ := fun z => exp (κ*z)
  let g : ℂ→ℂ := Gammaℝ
  let h : ℂ→ℂ := fun z => Gammaℝ (z+1)
  have hdg := gammaR_differentiableAt_right s hs
  have hsh : 0 < (s+1).re := by simp; linarith
  have hdh : DifferentiableAt ℂ h s := (gammaR_differentiableAt_right (s+1) hsh).comp s (differentiableAt_id.add_const 1)
  have hdf : DifferentiableAt ℂ f s := by dsimp [f]; fun_prop
  have hf : f s ≠ 0 := exp_ne_zero _
  have hg : g s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have hh : h s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hsh
  have he : (1:Hecke K).factor = fun z => (f z * g z^A)*h z^B := funext (trivial_hecke_factor K)
  rw [he, logDeriv_fun_mul (f:=fun z => f z*g z^A) (g:=fun z=>h z^B) s (mul_ne_zero hf (pow_ne_zero _ hg)) (pow_ne_zero _ hh) (hdf.mul (hdg.pow _)) (hdh.pow _),
    logDeriv_fun_mul (f:=f) (g:=fun z=>g z^A) s hf (pow_ne_zero _ hg) hdf (hdg.pow _),
    logDeriv_fun_pow hdg,logDeriv_fun_pow hdh]
  have hlog : logDeriv f s = κ := by
    unfold f
    rw [logDeriv_apply,(((hasDerivAt_id' s).const_mul κ).cexp).deriv]
    field_simp
  change logDeriv f s + _ + (B:ℂ)*logDeriv (fun z => Gammaℝ (z+1)) s = _
  rw [hlog,Nightfall.V21.Native.gammaR_shift_logDeriv s hs]
  simp [κ,A,B]

/-- Reality of every native coefficient, not just first-prime terms. -/
theorem native_mangoldt_real (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ((1:Hecke K).mangoldt n).im = 0 := by
  rw [mangoldt_one]
  rw [show (∑ x ∈ powers K n, (Real.log x.1.asIdeal.absNorm:ℂ)).im = ∑ x ∈ powers K n, ((Real.log x.1.asIdeal.absNorm:ℂ)).im from map_sum Complex.imAddGroupHom _ _]
  simp only [Complex.ofReal_im,Finset.sum_const_zero]

theorem native_mangoldt_real_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    |((1:Hecke K).mangoldt n).re| ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  exact (Complex.abs_re_le_norm _).trans (by simpa [mul_comm] using (1:Hecke K).norm_mangoldt n)

#print axioms native_arch_logDeriv
#print axioms native_mangoldt_real
#print axioms native_mangoldt_real_bound
end Nightfall.V21.Dedekind

```

## NativeFieldFormula (3 audited endpoints)

SHA-256 30b1f53985290a8999600500d1ca7799990ceaa0175c879ece8c4d6147e469ef

```lean
import NativeXiNormalized
import NativeArchLogDeriv
import Vendor.Whole.Dec25.InputJoins.DedekindDoubleFEFormula

noncomputable section
open NumberField Complex ComplexConjugate
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
open RH.InputJoins.DedekindFE.Formula
open scoped ArithmeticFunction
namespace Nightfall.V21.Dedekind

def nativeCoefficient (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  2*((1:Hecke K).mangoldt n).re

def nativeA (K : Type) [Field K] [NumberField K] : ℝ :=
  2*(InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K : ℕ)

def nativeB (K : Type) [Field K] [NumberField K] : ℝ :=
  2*(InfinitePlace.nrComplexPlaces K : ℕ)

theorem native_mangoldt_tsum (K : Type) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    (2:ℂ)*LSeries (1:Hecke K).mangoldt s =
      ∑' n : ℕ, (nativeCoefficient K n : ℂ)*(n:ℂ)^(-s) := by
  unfold LSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hre : (((1:Hecke K).mangoldt n).re : ℂ) = (1:Hecke K).mangoldt n := by
    apply Complex.ext
    · simp
    · simp [native_mangoldt_real K n]
  rw [nativeCoefficient,Complex.ofReal_mul,Complex.ofReal_ofNat,hre]
  by_cases hz : n=0
  · subst n
    simp [LSeries.term, mangoldt,LSeries.logMul]
  · rw [LSeries.term_of_ne_zero hz,Complex.cpow_neg]
    rw [div_eq_mul_inv,mul_assoc]

theorem normalizedNativeXi_fieldLine (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    FieldLine (normalizedNativeXi ξ) (nativeA K) (nativeB K)
      (Real.log (discr K).natAbs) (2*(Module.finrank ℚ K : ℝ)) (nativeCoefficient K) := by
  have h0 := native_xi_nonzero_zero K ξ hξ
  have hden : (2:ℂ)*ξ 0^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h0)
  refine ⟨?_,?_,?_,?_⟩
  · unfold nativeA
    rw [← InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    positivity
  · have : 0 < Module.finrank ℚ K := Module.finrank_pos
    positivity
  · intro n
    unfold nativeCoefficient
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (mul_le_mul_of_nonneg_left (native_mangoldt_real_bound K n) (by norm_num)).trans_eq (by ring)
  · intro s hs
    unfold normalizedNativeXi
    rw [show (fun s => ξ s^2/(2*ξ 0^2)) = (fun s => ξ s^2*(2*ξ 0^2)⁻¹) by funext s; rw [div_eq_mul_inv],
      logDeriv_mul_const s _ (inv_ne_zero hden),logDeriv_fun_pow (hξ.entire s),
      native_xi_logDerivative K ξ hξ s hs,native_arch_logDeriv K s (by linarith),
      ← native_mangoldt_tsum K s hs]
    unfold nativeA nativeB
    push_cast
    ring

/-- Actual autocorrelation explicit formula for native completed Dedekind
    zeta squared and normalized. All analytic/arithmetic hypotheses come
    directly from the native Hecke IsXi existence theorem. No RH premise. -/
theorem native_dedekind_autocorrelation_formula (K : Type) [Field K] [NumberField K]
    (x : ℝ) (hx : 1 < x) (g : ℝ→ℝ) (hg : IsWindow x g) :
    ∃ ξ : ℂ→ℂ, (1:Hecke K).IsXi 1 0 ξ ∧
      let Ξ := normalizedNativeXi ξ
      Summable (fun ρ : XiZeros Ξ => (xiDivisor Ξ ρ.val : ℝ)*(zeroTransform g ρ.val).re) ∧
      weilFormF (nativeA K) (nativeB K) (Real.log (discr K).natAbs) (nativeCoefficient K) x g =
      ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val : ℝ)*(zeroTransform g ρ.val).re := by
  obtain ⟨ξ,hξ⟩ := actual_dedekind_xi_exists K
  haveI := normalizedNativeXi_zeroData K ξ hξ
  refine ⟨ξ,hξ,?_⟩
  exact explicit_formula (normalizedNativeXi_fieldLine K ξ hξ) x hx g hg

#print axioms native_mangoldt_tsum
#print axioms normalizedNativeXi_fieldLine
#print axioms native_dedekind_autocorrelation_formula
end Nightfall.V21.Dedekind

```

## NativeLocalZeroCount (2 audited endpoints)

SHA-256 b13427bd7248cb3463669b5b699e66ef594dd03e67f6674c8cde45a492cc7ba8

```lean
import NativeDedekindXi
import NativeArchFactor
import GaussianModel.Foundations.Hecke.LFunctions.Growth
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
open NumberField Complex Filter Set Metric
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
namespace Nightfall.V21.Dedekind

/-- Polynomial bound for the actual pole-cleared Dedekind zeta on the
    half strip used for Jensen. GLN's IsXi.norm_le is unconditional. -/
theorem native_poleCleared_polynomial (K : Type) [Field K] [NumberField K]
    (ξ E : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ)
    (hE : (1:Hecke K).IsPoleClearedLFunction 1 0 E)
    (he : ∀ s, (s-0*I)^1*E s = ξ s/(1:Hecke K).factor s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ s : ℂ, -1/2 ≤ s.re →
      ‖E s‖ ≤ C*(‖s‖+3)^N := by
  obtain ⟨B,hB,hseries⟩ := series_near
  let d := Module.finrank ℚ K
  let D := Fintype.card (InfinitePlace K)
  let L : ℝ := (1:Hecke K).level
  let M := Real.exp (B*d)
  have hd : 0 < d := Module.finrank_pos
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (1:Hecke K).level_pos)
  let N := 6*D+1
  refine ⟨2*L*M,by nlinarith, N,?_⟩
  intro s hs
  have hr : 1 ≤ ‖s‖+3 := by linarith [norm_nonneg s]
  by_cases h4 : s.re ≤ 4
  · have h := hξ.norm_le hE he hM (fun s hs => (hseries (1:Hecke K) s hs).1) hs h4
    have hpoly : ‖(1:Hecke K).poly s‖ ≤ (‖s‖+3)^(2*D) := by
      unfold poly
      rw [norm_prod]
      calc
        _ ≤ ∏ v : InfinitePlace K, (‖s‖+3)^2 := by
          apply Finset.prod_le_prod₀
          · intro v hv; positivity
          · intro v hv
            rw [trivial_hecke_shift,add_zero,norm_pow]
            have hnorm : ‖s+3‖ ≤ ‖s‖+3 := by simpa using norm_add_le s 3
            have hm : v.mult ≤ 2 := by unfold InfinitePlace.mult; split <;> decide
            exact (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans (pow_le_pow_right₀ hr hm)
        _ = _ := by simp [D,pow_mul]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ((‖s‖+3)^(2*D))^3 := pow_le_pow_left₀ (norm_nonneg _) hpoly _
      _ = (‖s‖+3)^(6*D) := by rw [← pow_mul]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ hr (by omega)
  · rw [hE.eq (by linarith)]
    simp only [ofReal_zero,zero_mul,sub_zero,pow_one,norm_mul]
    have hnorm : ‖s-1‖ ≤ ‖s‖+3 := (by simpa using norm_sub_le s 1 : ‖s-1‖ ≤ ‖s‖+1).trans (by linarith)
    have hser := (hseries (1:Hecke K) s (by linarith)).1
    have hp : ‖s‖+3 ≤ (‖s‖+3)^N := by simpa using pow_le_pow_right₀ hr (show 1 ≤ N by omega)
    nlinarith [mul_le_mul hnorm hser (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hp (show 0 ≤ M by positivity),
      mul_le_mul_of_nonneg_right (show M ≤ 2*L*M by nlinarith) (show 0 ≤ (‖s‖+3)^N by positivity)]

/-- Bound on the sum of actual divisor multiplicities in a disc containing
    the unit-height critical strip. No RH or global zero density assumed. -/
theorem native_poleCleared_localCount (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ E : ℂ→ℂ, (1:Hecke K).IsPoleClearedLFunction 1 0 E ∧
    (∀ s, (s-0*I)^1*E s = ξ s/(1:Hecke K).factor s) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      (∑ᶠ z, (MeromorphicOn.divisor E (closedBall (2+(t:ℂ)*I) (9/4)) z : ℝ))
        ≤ C * Real.log (|t|+2) := by
  obtain ⟨E,hE,he⟩ := hξ.exists_E
  obtain ⟨A,hA,N,hpoly⟩ := native_poleCleared_polynomial K ξ E hξ hE he
  obtain ⟨B,hB,hseries⟩ := series_near
  let M := Real.exp (B*(Module.finrank ℚ K:ℝ))
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  let κ := Real.log ((5/2:ℝ)/(9/4))
  have hκ : 0 < κ := Real.log_pos (by norm_num)
  let D := Real.log (A*M)+(N:ℝ)*Real.log 4
  have hD : 0 ≤ D := by
    unfold D
    exact add_nonneg (Real.log_nonneg (by nlinarith)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine ⟨E,hE,he,(D/Real.log 2+N)/κ,by positivity,?_⟩
  intro t
  let c : ℂ := 2+(t:ℂ)*I
  have hc : c.re = 2 := by simp [c]
  have hn1 : 1 ≤ ‖c-1‖ := by
    have h := Complex.re_le_norm (c-1)
    simp [hc] at h
    linarith
  have hc0 : E c ≠ 0 := hE.ne_zero (by rw [hc]; norm_num)
  have hlow : 1 ≤ M*‖E c‖ := by
    have hh := (hseries (1:Hecke K) c (by rw [hc]; norm_num)).2
    rw [hE.eq (by rw [hc]; norm_num)]
    simp only [ofReal_zero,zero_mul,sub_zero,pow_one,norm_mul]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hn1 (norm_nonneg ((1:Hecke K).series c)),show 0 ≤ M by positivity])
  let P := A*(|t|+8)^N
  have hP : 1 ≤ P := by
    have hp : 1 ≤ (|t|+8)^N := one_le_pow₀ (by linarith [abs_nonneg t])
    nlinarith
  have hdif : AnalyticOnNhd ℂ E (closedBall c |(5/2:ℝ)|) := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hE.mild.1).mono (subset_univ _)
  have hbound : ∀ z ∈ sphere c |(5/2:ℝ)|, ‖E z‖ ≤ P := by
    intro z hz
    rw [mem_sphere,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/2),dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z-c)
    rw [sub_re,hc,hz] at hre
    have hzre : -1/2 ≤ z.re := by linarith [(abs_le.mp hre).1]
    have hnorm := norm_add_le (z-c) c
    rw [sub_add_cancel,hz] at hnorm
    have hcnorm : ‖c‖ ≤ 2+|t| := by
      unfold c
      exact (norm_add_le _ _).trans (by simp [Complex.norm_real,Real.norm_eq_abs])
    exact (hpoly z hzre).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) (by linarith))
  have hcount := hdif.sum_divisor_le (r:=9/4) (R:=5/2) (by norm_num) (by norm_num) hP hc0 hbound
  have hfs := (MeromorphicOn.divisor E (closedBall c |(9/4:ℝ)|)).finiteSupport (isCompact_closedBall ..)
  change (∑ᶠ z, (MeromorphicOn.divisor E (closedBall c (9/4)) z : ℝ)) ≤ _
  have habs : |(9/4:ℝ)| = 9/4 := abs_of_pos (by norm_num)
  rw [habs] at hcount hfs
  have heq := (map_finsum (Int.castRingHom ℝ) hfs).symm
  change (∑ᶠ z, (MeromorphicOn.divisor E (closedBall c (9/4)) z : ℝ)) = (((∑ᶠ z, MeromorphicOn.divisor E (closedBall c (9/4)) z):ℤ):ℝ) at heq
  rw [heq]
  refine hcount.trans ?_
  have hden : 0 < ‖E c‖ := norm_pos_iff.mpr hc0
  have hratio : P/‖E c‖ ≤ P*M := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ P by linarith)]
  have hlog := Real.log_le_log (by positivity : 0 < P/‖E c‖) hratio
  have hPM : Real.log (P*M) = Real.log (A*M) + (N:ℝ)*Real.log (|t|+8) := by
    unfold P
    rw [mul_right_comm,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  rw [hPM] at hlog
  have htlog : Real.log (|t|+8) ≤ Real.log 4 + Real.log (|t|+2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ |t|+2 by linarith [abs_nonneg t])
  have hconst : D ≤ D/Real.log 2*Real.log (|t|+2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    exact mul_le_mul_of_nonneg_left hl hD
  have h := mul_le_mul_of_nonneg_left htlog (show 0 ≤ (N:ℝ) by positivity)
  change Real.log (P/‖E c‖)/κ ≤ (D/Real.log 2+N)/κ*Real.log (|t|+2)
  rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hκ]
  unfold D at hconst
  linarith
#print axioms native_poleCleared_polynomial
#print axioms native_poleCleared_localCount
end Nightfall.V21.Dedekind

```

## NativeXiLocalCountBridge (2 audited endpoints)

SHA-256 28ab4cfb5fd38a1bfdeefef39fdb6ddbeba5a0431ddc06db25f00a9b75aac919

```lean
import NativeLocalZeroCount
import NativeXiNormalized

noncomputable section
open NumberField Complex Filter Topology Set Metric
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
open RH.FieldWeilLevels.Xi
namespace Nightfall.V21.Dedekind

/-- Pole-cleared E and native ξ have the same actual analytic order in
    the critical strip. All Gamma factors are nonvanishing there. -/
theorem native_xi_order_eq_poleCleared (K : Type) [Field K] [NumberField K]
    (ξ E : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ)
    (hE : (1:Hecke K).IsPoleClearedLFunction 1 0 E)
    (he : ∀ s, (s-0*I)^1*E s = ξ s/(1:Hecke K).factor s)
    (z : ℂ) (hz : 0 < z.re) :
    analyticOrderAt ξ z = analyticOrderAt E z := by
  have hne : (1:Hecke K).factor z ≠ 0 := (1:Hecke K).factor_ne_zero hz
  have hf : AnalyticAt ℂ (1:Hecke K).factor z := by
    have ha := (Complex.analyticOnNhd_univ_iff_differentiable.mpr (1:Hecke K).mild_factor.1) z (mem_univ z)
    have hb := ha.inv (inv_ne_zero hne)
    have hh : (fun s : ℂ => ((1:Hecke K).factor s)⁻¹)⁻¹ = (1:Hecke K).factor := by funext s; exact inv_inv _
    rw [hh] at hb
    exact hb
  have hEa := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hE.mild.1) z (mem_univ z)
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hEeq : ξ =ᶠ[𝓝 z] (fun s => s*E s) * (1:Hecke K).factor := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with s hs
    change ξ s = (s*E s)*(1:Hecke K).factor s
    have h := he s
    simp only [ofReal_zero,zero_mul,sub_zero,pow_one] at h
    exact (eq_div_iff ((1:Hecke K).factor_ne_zero hs)).mp h |>.symm
  rw [analyticOrderAt_congr hEeq]
  change analyticOrderAt ((id*E)*(1:Hecke K).factor) z = _
  rw [analyticOrderAt_mul (analyticAt_id.mul hEa) hf,
      hf.analyticOrderAt_eq_zero.mpr hne,add_zero]
  change analyticOrderAt ((id : ℂ→ℂ)*E) z = _
  rw [analyticOrderAt_mul analyticAt_id hEa,analyticAt_id.analyticOrderAt_eq_zero.mpr hz0,zero_add]
/-- Uniform local zero count for the actual completed Dedekind Xi, with
    multiplicity and with no assumption on the real parts beyond the
    proved strict critical strip. -/
theorem native_xi_local_zero_count (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ S : Finset ℂ,
      (∀ z ∈ S, ξ z = 0 ∧ |z.im-t| ≤ 1) →
      ∑ z ∈ S, (MeromorphicOn.divisor ξ Set.univ z : ℝ) ≤ C*Real.log (|t|+2) := by
  classical
  obtain ⟨E,hE,he,C,hC,hcount⟩ := native_poleCleared_localCount K ξ hξ
  refine ⟨C,hC,?_⟩
  intro t S hS
  let c : ℂ := 2+(t:ℂ)*I
  let U := closedBall c (9/4)
  have hEana : AnalyticOnNhd ℂ E U := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hE.mild.1).mono (subset_univ _)
  have hξana := Complex.analyticOnNhd_univ_iff_differentiable.mpr hξ.entire
  have hSU : ∀ z ∈ S, z ∈ U := by
    intro z hz
    obtain ⟨h0,ht⟩ := hS z hz
    obtain ⟨hre0,hre1⟩ := actual_dedekind_xi_zero_strict_strip K ξ hξ z h0
    change z ∈ closedBall c (9/4)
    rw [mem_closedBall,dist_eq_norm]
    have hsq : ‖z-c‖^2 = (z.re-2)^2+(z.im-t)^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp [c]
      ring
    have h1 : (z.re-2)^2 ≤ 4 := by nlinarith
    have h2 : (z.im-t)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr ht
    nlinarith [norm_nonneg (z-c)]
  have hEq (z : ℂ) (hz : z ∈ S) :
      MeromorphicOn.divisor ξ Set.univ z = MeromorphicOn.divisor E U z := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hξana (mem_univ z),MeromorphicOn.AnalyticOnNhd.divisor_apply hEana (hSU z hz)]
    rw [native_xi_order_eq_poleCleared K ξ E hξ hE he z
      (actual_dedekind_xi_zero_strict_strip K ξ hξ z (hS z hz).1).1]
  let f : ℂ→ℝ := fun z => MeromorphicOn.divisor E U z
  have hfs : f.support.Finite := ((MeromorphicOn.divisor E U).finiteSupport (isCompact_closedBall ..)).subset
    (fun z hz => by simpa [f,Function.mem_support] using hz)
  have hnn (z : ℂ) : 0 ≤ f z := by
    have hz : (0:ℤ) ≤ MeromorphicOn.divisor E U z := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hEana) z
    change 0 ≤ (MeromorphicOn.divisor E U z : ℝ)
    exact_mod_cast hz
  calc
    _ = ∑ z ∈ S, f z := Finset.sum_congr rfl (fun z hz => by unfold f; rw [hEq z hz])
    _ ≤ ∑ z ∈ S ∪ hfs.toFinset, f z := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => hnn z)
    _ = ∑ᶠ z, f z := (finsum_eq_sum_of_support_subset f (by
      intro z hz
      exact Finset.mem_union_right _ (Set.Finite.mem_toFinset hfs |>.mpr hz))).symm
    _ ≤ _ := hcount t
#print axioms native_xi_local_zero_count
#print axioms native_xi_order_eq_poleCleared
end Nightfall.V21.Dedekind

```

## NativeGeneralFieldFormula (1 audited endpoints)

SHA-256 fd8a23bc3a0504fec28e040ed516d1f2e415f31f8f8cb2709cb87026f4e075ac

```lean
import NativeFieldFormula
import Vendor.Whole.Dec24.FieldWeilLevels.GeneralFieldFormula

noncomputable section
open NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.InputJoins.DedekindFE.Formula RH.FieldWeilLevels.Formula
namespace Nightfall.V21.Dedekind

/-- Unconditional exact explicit formula for the actual normalized native
    Dedekind Xi and every real even smooth compactly supported test,
    not restricted to autocorrelations. -/
theorem native_general_dedekind_formula (K : Type) [Field K] [NumberField K]
    (ξ : ℂ→ℂ) (hξ : (1:Hecke K).IsXi 1 0 ξ)
    (x : ℝ) (hx : 1 < x) (g : ℝ→ℝ) (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    let Ξ := normalizedNativeXi ξ
    (Real.pi:ℂ)*∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ)*mellinWindow g ρ.val =
      4*(Real.pi:ℂ)*(poleMoment g:ℂ)
      + (nativeA K:ℂ)*(∫ τ : ℝ, mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*I) *
        archFun 0 (Real.log (discr K).natAbs/nativeA K) (((1/2:ℝ):ℂ)+(τ:ℂ)*I))
      + (nativeB K:ℂ)*(∫ τ : ℝ, mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*I) *
        archFun 1 0 (((1/2:ℝ):ℂ)+(τ:ℂ)*I))
      - 2*(Real.pi:ℂ)*generalPrimeComb (nativeCoefficient K) g ε := by
  haveI := normalizedNativeXi_zeroData K ξ hξ
  exact general_explicit_formula (normalizedNativeXi_fieldLine K ξ hξ) x hx g hg ε hε
#print axioms native_general_dedekind_formula
end Nightfall.V21.Dedekind

```
