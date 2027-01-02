# Unconditional native Dedekind zero excess for unequal zeta functions — exact kernel proof
Native Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and GLN 9924a353b78b2920c20fdf585ae0e302d6206451. All 30 named endpoints in this batch compiled and independently kernel replayed via NativeUnequalZeta (exit zero, 351 cumulative). The endpoint native_unequal_zeta_loglog_both proves the actual arbitrary unequal Dedekind zeta functions of equal degree have positive AND negative complex-coordinate ordinary zero multiplicity excess proportional to log log U inside every sufficiently high interval of width proportional to log log U. The earlier good-prime witness premise is now discharged: exact finite ramified Euler factor cancellation, real half-line and entire identity, prime logarithm isolation at nonreal roots, strict-strip nonvanishing, actual LSeries equality. No RH/Artin holomorphy assumptions or equal discriminant/signature assumptions. The global linear consequence and Artin/automorphic generalizations are still separate work. Generic contour source latticedefect/unified-field-lean 682fce3d91954471fd53fe5ed27e881efff7a4ec (not redistributed).

## NativeResidueCoeff
```lean
import NativeRamifiedDegree
import NativeEuler

noncomputable section
open NumberField IsDedekindDomain GaussianFoundations.Statement
open GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
open GaussianFoundations.Motives.Conductors Finset Complex
namespace Nightfall.V21.Dedekind

theorem actual_residueDegree_pos (K:Type) [Field K] [NumberField K]
    {p:ℕ} (hp:p.Prime) (v:HeightOneSpectrum (𝓞 K)) (hv:v∈actualPrimesAbove K p hp) :
    0<actualResidueDegree K p v := by
  by_contra! h
  have he : actualResidueDegree K p v=0 := by omega
  have hh := actual_residueDegree_norm K hp v hv
  rw [he,pow_zero,Ideal.absNorm_eq_one_iff] at hh
  exact v.2.ne_top hh

/-- Exact native Dedekind logarithmic coefficient at every rational prime
    power, including ramified primes. -/
theorem native_logCoeff_residueDegree (K:Type) [Field K] [NumberField K]
    {p j:ℕ} (hp:p.Prime) (hj:0<j) :
    (j:ℝ)*nativeDedekindLogCoeff K (p^j) =
      ∑ v∈actualPrimesAbove K p hp with actualResidueDegree K p v ∣ j,
        (actualResidueDegree K p v:ℝ) := by
  classical
  have h := native_mangoldt_residueDegree K hp hj
  rw [mangoldt,LSeries.logMul,← Complex.natCast_log,Nat.cast_pow,Real.log_pow] at h
  have hl : (Real.log (p:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have h' : (Real.log (p:ℝ):ℂ) *
      ((j:ℂ)*((1:Hecke K).logCoeff (p^j))) =
      (Real.log (p:ℝ):ℂ)*
      ((∑ v∈actualPrimesAbove K p hp with actualResidueDegree K p v ∣ j,
         actualResidueDegree K p v:ℕ):ℂ) := by
    push_cast at h
    rw [← Complex.natCast_log] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm,Nat.cast_sum] using h
  have e := congrArg Complex.re (mul_left_cancel₀ hl h')
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    nativeDedekindLogCoeff] at e ⊢
  exact_mod_cast e

#print axioms actual_residueDegree_pos
#print axioms native_logCoeff_residueDegree
end Nightfall.V21.Dedekind

```
## LocalEulerLog
```lean
import NativeResidueCoeff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.EulerProduct.Basic

noncomputable section
open NumberField IsDedekindDomain Finset
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

def degreeLogTerm (d:ℕ) (q:ℝ) (k:ℕ) : ℝ :=
  if d∣k+1 then (d:ℝ)/(k+1:ℕ)*q^(k+1) else 0

/-- Actual geometric logarithm of a single residue-degree Euler factor. -/
theorem degreeLogTerm_sum (d:ℕ) (hd:0<d) (q:ℝ) (hq:0≤q) (hq1:q<1) :
    Summable (degreeLogTerm d q) ∧
    (∑' k,degreeLogTerm d q k) = -Real.log (1-q^d) := by
  have hs : Summable (degreeLogTerm d q) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq1).mul_left ((d:ℝ)*q))
    intro k
    unfold degreeLogTerm
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity),pow_succ]
      have hd' : (0:ℝ)≤d := by positivity
      have hk : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
      have hb : (d:ℝ)/(k+1:ℕ)≤d := div_le_self hd' hk
      calc
        _ ≤ (d:ℝ)*(q^k*q) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; positivity
  refine ⟨hs,?_⟩
  let e (k:ℕ) := d*(k+1)-1
  have he1 (k:ℕ) : e k+1=d*(k+1) := by
    dsimp [e]
    have h := Nat.mul_pos hd (show 0<k+1 by omega)
    omega
  have he : Function.Injective e := by
    intro i j h
    have hh : d*(i+1)=d*(j+1) := by rw [←he1,←he1,h]
    have h' := Nat.eq_of_mul_eq_mul_left hd hh
    omega
  have hrange : Function.support (degreeLogTerm d q)⊆Set.range e := by
    intro j hj
    have hdiv : d∣j+1 := by
      by_contra! h
      exact hj (by simp [degreeLogTerm,h])
    obtain ⟨k,hk⟩ := hdiv
    have hkp : 0<k := by
      by_contra! h
      have hk0:k=0 := by omega
      rw [hk0,mul_zero] at hk
      omega
    refine ⟨k-1,?_⟩
    dsimp [e]
    rw [Nat.sub_add_cancel (by omega : 1≤k),←hk]
    omega
  have hmatch (k:ℕ) : degreeLogTerm d q (e k) = (q^d)^(k+1)/(k+1:ℕ) := by
    unfold degreeLogTerm
    rw [he1,if_pos (dvd_mul_right d (k+1)),Nat.cast_mul,pow_mul]
    have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    field_simp [hd'] <;> ring
  rw [← he.tsum_eq hrange]
  simp_rw [hmatch]
  have hqd : |q^d|<1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hq hq1 hd.ne'
  simpa [Nat.cast_add] using (Real.hasSum_pow_div_log_of_abs_lt_one hqd).tsum_eq

#print axioms degreeLogTerm_sum
end Nightfall.V21.Dedekind

```
## NativeLocalEulerSum
```lean
import LocalEulerLog

noncomputable section
open NumberField IsDedekindDomain Finset Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

theorem native_local_log_sum (K:Type) [Field K] [NumberField K]
    (p:Nat.Primes) (s:ℝ) (hs:1<s) :
    (∑' k:ℕ, nativeDedekindLogCoeff K ((p:ℕ)^(k+1))/(((p:ℕ)^(k+1):ℕ):ℝ)^s) =
      ∑ v∈actualPrimesAbove K p p.prop,
        -Real.log (1-((p:ℝ)^(-s))^(actualResidueDegree K p v)) := by
  classical
  let q := (p:ℝ)^(-s)
  let T := actualPrimesAbove K p p.prop
  have hp : 1<(p:ℝ) := by exact_mod_cast p.prop.one_lt
  have hq : 0<q := Real.rpow_pos_of_pos (by linarith) _
  have hq1 : q<1 := by
    dsimp [q]; exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hterm (k:ℕ) :
      nativeDedekindLogCoeff K ((p:ℕ)^(k+1))/(((p:ℕ)^(k+1):ℕ):ℝ)^s =
      ∑ v∈T,degreeLogTerm (actualResidueDegree K p v) q k := by
    have h := native_logCoeff_residueDegree K p.prop (show 0<k+1 by omega)
    have hkp : (0:ℝ)<(k+1:ℕ) := by positivity
    have he : nativeDedekindLogCoeff K ((p:ℕ)^(k+1))=
        (∑ v∈T with actualResidueDegree K p v∣k+1,(actualResidueDegree K p v:ℝ))/(k+1:ℕ) := by
      apply (eq_div_iff hkp.ne').2
      rw [mul_comm]; exact h
    rw [he]
    have he' : ((((p:ℕ)^(k+1):ℕ):ℝ)^s)⁻¹=q^(k+1) := by
      dsimp [q]
      rw [Nat.cast_pow,← Real.rpow_neg (by positivity),← Real.rpow_natCast_mul (by positivity)]
      rw [show ((p:ℝ)^(-s))^(k+1) = ((p:ℝ)^(-s))^((k+1:ℕ):ℝ) by rw [Real.rpow_natCast],← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [div_eq_mul_inv _ ((((p:ℕ)^(k+1):ℕ):ℝ)^s),he',Finset.sum_div,Finset.sum_mul]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    unfold degreeLogTerm
    rfl
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun v hv=>
    (degreeLogTerm_sum (actualResidueDegree K p v) (actual_residueDegree_pos K p.prop v hv) q hq.le hq1).1)]
  apply Finset.sum_congr rfl
  intro v hv
  exact (degreeLogTerm_sum _ (actual_residueDegree_pos K p.prop v hv) q hq.le hq1).2

#print axioms native_local_log_sum
end Nightfall.V21.Dedekind

```
## NativeFiniteEulerCorrection
```lean
import NativeLocalEulerSum
import NativeXiSymmetry

noncomputable section
open NumberField Complex Finset
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

theorem native_logTerms_summable (K:Type) [Field K] [NumberField K] (s:ℝ) (hs:1<s) :
    Summable (fun n:ℕ=>nativeDedekindLogCoeff K n/(n:ℝ)^s) := by
  have hsc : 1 < (s:ℂ).re := by simpa using hs
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) (s:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt hsc)
  have hr := (Complex.hasSum_re hsum.hasSum).summable
  refine hr.congr (fun n => ?_)
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hsc),
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), Complex.div_ofReal_re]
  rfl

/-- The difference of native logarithmic Euler sums supported over S is
    a finite explicit sum of the local residue-degree logarithms. -/
theorem native_finite_euler_log_correction (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (S:Finset Nat.Primes)
    (hmatch:∀ p:Nat.Primes,p∉S→∀ j:ℕ,0<j→nativeDedekindLogCoeff K ((p:ℕ)^j)=nativeDedekindLogCoeff L ((p:ℕ)^j))
    (s:ℝ) (hs:1<s) :
    Real.log ‖dedekindZeta K (s:ℂ)‖ - Real.log ‖dedekindZeta L (s:ℂ)‖ =
      ∑ p∈S, ((∑ v∈actualPrimesAbove K p p.prop,-Real.log (1-((p:ℝ)^(-s))^(actualResidueDegree K p v))) -
       (∑ v∈actualPrimesAbove L p p.prop,-Real.log (1-((p:ℝ)^(-s))^(actualResidueDegree L p v)))) := by
  classical
  let a (n:ℕ) := nativeDedekindLogCoeff K n/(n:ℝ)^s
  let b (n:ℕ) := nativeDedekindLogCoeff L n/(n:ℝ)^s
  let f (n:ℕ) := a n-b n
  have ha : Summable a := native_logTerms_summable K s hs
  have hb : Summable b := native_logTerms_summable L s hs
  have hf : Summable f := ha.sub hb
  have hsup : Function.support f⊆{n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by simp [f,a,b,nativeLogCoeff_support K n h,nativeLogCoeff_support L n h])
  rw [actual_native_dedekind_log_tsum K s hs,actual_native_dedekind_log_tsum L s hs]
  change (∑' n,a n)-(∑' n,b n)=_
  rw [← ha.tsum_sub hb]
  change (∑' n,f n)=_
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsup]
  rw [tsum_eq_sum (s:=S)]
  · apply sum_congr rfl
    intro p _
    have hinj : Function.Injective (fun k:ℕ=>(p:ℕ)^(k+1)) :=
      (strictMono_nat_of_lt_succ (pow_lt_pow_right₀ p.prop.one_lt <| lt_add_one <| · + 1)).injective
    have ha' : Summable (fun k:ℕ=>a ((p:ℕ)^(k+1))) := ha.comp_injective hinj
    have hb' : Summable (fun k:ℕ=>b ((p:ℕ)^(k+1))) := hb.comp_injective hinj
    change (∑' k:ℕ,(a ((p:ℕ)^(k+1))-b ((p:ℕ)^(k+1))))=_
    rw [ha'.tsum_sub hb']
    exact congrArg₂ Sub.sub (native_local_log_sum K p s hs) (native_local_log_sum L p s hs)
  · intro p hp
    have hzero (k:ℕ) : f ((p:ℕ)^(k+1))=0 := by simp [f,a,b,hmatch p hp (k+1) (by omega)]
    simp_rw [hzero]
    simp

#print axioms native_logTerms_summable
#print axioms native_finite_euler_log_correction
end Nightfall.V21.Dedekind

```
## NativePositiveZeta
```lean
import NativeFiniteEulerCorrection

noncomputable section
open NumberField Complex IsDedekindDomain
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke GaussianFoundations.HeckeCharacters₂
namespace Nightfall.V21.Dedekind

theorem trivial_logCoeff_real (K:Type) [Field K] [NumberField K] (n:ℕ) :
    ((1:Hecke K).logCoeff n).im=0 := by
  unfold logCoeff
  rw [show (∑ x∈powers K n, (1:Hecke K).χ x.1.asIdeal ^ (x.2:ℕ)/(x.2:ℕ)).im =
      ∑ x∈powers K n, ((1:Hecke K).χ x.1.asIdeal ^ (x.2:ℕ)/(x.2:ℕ)).im from
      map_sum Complex.imAddGroupHom _ _]
  apply Finset.sum_eq_zero
  intro x _
  rw [one_χ x.1.ne_bot,one_pow]
  simp [Complex.div_im]

theorem native_dedekindZeta_positive_real (K:Type) [Field K] [NumberField K]
    (s:ℝ) (hs:1<s) :
    dedekindZeta K (s:ℂ)=(‖dedekindZeta K (s:ℂ)‖:ℂ) ∧ 0<‖dedekindZeta K (s:ℂ)‖ := by
  have hsc : 1<(s:ℂ).re := by simpa
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) (s:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt hsc)
  let Z := LSeries ((1:Hecke K).logCoeff) (s:ℂ)
  have him : Z.im=0 := by
    unfold Z LSeries
    rw [Complex.im_tsum hsum]
    calc
      _ = ∑' _ : ℕ,(0:ℝ) := by
        apply tsum_congr
        intro n
        rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hsc),← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow (by positivity),Complex.div_ofReal_im,trivial_logCoeff_real]
        simp
      _ = _ := by simp
  have he : dedekindZeta K (s:ℂ)=Complex.exp Z := by
    rw [← trivial_series_eq_dedekind K hsc,(1:Hecke K).series_eq_exp hsc]
  have hz : Z=(Z.re:ℂ) := by apply Complex.ext <;> simp [him]
  rw [he,hz,← Complex.ofReal_exp,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨rfl,Real.exp_pos _⟩

#print axioms trivial_logCoeff_real
#print axioms native_dedekindZeta_positive_real
end Nightfall.V21.Dedekind

```
## EulerFactorPolynomial
```lean
import NativeFiniteEulerCorrection
import Mathlib.Data.Multiset.UnionInter

noncomputable section
open NumberField Complex Finset
namespace Nightfall.V21.Dedekind

abbrev EulerDatum := Nat.Primes×ℕ

def EulerFactor (a:EulerDatum) (s:ℂ) : ℂ :=
  1-Complex.exp (-(a.2:ℂ)*(Real.log (a.1.val:ℝ):ℂ)*s)

def EulerProduct (A:Multiset EulerDatum) (s:ℂ) : ℂ :=
  (A.map (fun a=>EulerFactor a s)).prod

def EulerLogSum (A:Multiset EulerDatum) (s:ℝ) : ℝ :=
  (A.map (fun a=>Real.log (1-((a.1.val:ℝ)^(-s))^a.2))).sum

def nativeEulerData (K:Type) [Field K] [NumberField K] (S:Finset Nat.Primes) : Multiset EulerDatum :=
  S.val.bind (fun p=>(actualPrimesAbove K p p.prop).val.map (fun v=>(p,actualResidueDegree K p v)))

theorem nativeEulerData_degree_pos (K:Type) [Field K] [NumberField K] (S:Finset Nat.Primes) :
    ∀ a∈nativeEulerData K S,0<a.2 := by
  intro a ha
  unfold nativeEulerData at ha
  obtain ⟨p,hp,h⟩ := Multiset.mem_bind.mp ha
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp h
  exact actual_residueDegree_pos K p.prop v hv

theorem EulerProduct_entire (A:Multiset EulerDatum) : Differentiable ℂ (EulerProduct A) := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [show EulerProduct 0=(fun _ : ℂ => (1:ℂ)) by funext s; simp [EulerProduct]]
    exact differentiable_const _
  | cons a A ih =>
    have he : EulerProduct (a::ₘ A) = fun s=>EulerFactor a s*EulerProduct A s := by
      funext s; simp [EulerProduct]
    rw [he]
    have hF : Differentiable ℂ (EulerFactor a) := by unfold EulerFactor; fun_prop
    exact hF.mul ih

theorem EulerFactor_real_pos (a:EulerDatum) (hd:0<a.2) (s:ℝ) (hs:0<s) :
    EulerFactor a (s:ℂ) = ((1-((a.1.val:ℝ)^(-s))^a.2):ℝ) ∧
      0<1-((a.1.val:ℝ)^(-s))^a.2 := by
  have hp : 1<(a.1.val:ℝ) := by exact_mod_cast a.1.prop.one_lt
  have hq := Real.rpow_pos_of_pos (show 0<(a.1.val:ℝ) by linarith) (-s)
  have hq1 : (a.1.val:ℝ)^(-s)<1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  constructor
  · unfold EulerFactor
    have he : Complex.exp (-(a.2:ℂ)*(Real.log (a.1.val:ℝ):ℂ)*(s:ℂ)) =
        (((a.1.val:ℝ)^(-s))^a.2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0≤(a.1.val:ℝ)),Real.rpow_def_of_pos (by linarith : 0<(a.1.val:ℝ)),Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [he]; push_cast; rfl
  · exact sub_pos.mpr (pow_lt_one₀ hq.le hq1 hd.ne')

theorem EulerProduct_real_log (A:Multiset EulerDatum) (hA:∀ a∈A,0<a.2)
    (s:ℝ) (hs:0<s) :
    EulerProduct A (s:ℂ) = (Real.exp (EulerLogSum A s):ℂ) := by
  induction A using Multiset.induction_on with
  | empty => simp [EulerProduct,EulerLogSum]
  | cons a A ih =>
    have ha := EulerFactor_real_pos a (hA a (by simp)) s hs
    have h := ih (fun b hb=>hA b (by simp [hb]))
    simp only [EulerProduct,Multiset.map_cons,Multiset.prod_cons] at *
    simp only [EulerLogSum,Multiset.map_cons,Multiset.sum_cons] at *
    rw [ha.1,h,Real.exp_add,Real.exp_log ha.2]
    push_cast
    rfl

theorem EulerLogSum_add (A B:Multiset EulerDatum) (s:ℝ) :
    EulerLogSum (A+B) s=EulerLogSum A s+EulerLogSum B s := by simp [EulerLogSum]

theorem nativeEulerData_log (K:Type) [Field K] [NumberField K] (S:Finset Nat.Primes) (s:ℝ) :
    EulerLogSum (nativeEulerData K S) s =
      ∑ p∈S,∑ v∈actualPrimesAbove K p p.prop, Real.log (1-((p.val:ℝ)^(-s))^(actualResidueDegree K p v)) := by
  classical
  unfold nativeEulerData EulerLogSum
  simp only [Multiset.map_bind,Multiset.sum_bind,Multiset.map_map,Function.comp_def]
  rfl

#print axioms nativeEulerData_degree_pos
#print axioms EulerProduct_entire
#print axioms EulerFactor_real_pos
#print axioms EulerProduct_real_log
#print axioms EulerLogSum_add
#print axioms nativeEulerData_log
end Nightfall.V21.Dedekind

```
## NativeReciprocalArch
```lean
import NativeDedekindXi
import NativeArchFactor

noncomputable section
open NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

def nativeReciprocalArch (K:Type) [Field K] [NumberField K] (s:ℂ) : ℂ :=
  Complex.exp (-(Real.log (discr K).natAbs/2*s))*
    ((Gammaℝ s)⁻¹)^(InfinitePlace.nrRealPlaces K+InfinitePlace.nrComplexPlaces K)*
    ((Gammaℝ (s+1))⁻¹)^(InfinitePlace.nrComplexPlaces K)

theorem nativeReciprocalArch_entire (K:Type) [Field K] [NumberField K] :
    Differentiable ℂ (nativeReciprocalArch K) := by
  unfold nativeReciprocalArch
  have h1 : Differentiable ℂ (fun s:ℂ=>Complex.exp (-(Real.log (discr K).natAbs/2*s))) := by fun_prop
  have h2 := differentiable_Gammaℝ_inv.pow (InfinitePlace.nrRealPlaces K+InfinitePlace.nrComplexPlaces K)
  have h3 := ((differentiable_Gammaℝ_inv).comp (differentiable_id.add_const 1)).pow (InfinitePlace.nrComplexPlaces K)
  exact (h1.mul h2).mul h3

theorem nativeReciprocalArch_nonreal (K:Type) [Field K] [NumberField K] (s:ℂ) (hs:s.im≠0) :
    nativeReciprocalArch K s≠0 := by
  have h1 : Gammaℝ s≠0 := by
    intro h
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp h
    apply hs
    rw [hn]
    simp [Complex.mul_im]
  have h2 : Gammaℝ (s+1)≠0 := by
    intro h
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp h
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi
    exact hs hi
  unfold nativeReciprocalArch
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (inv_ne_zero h1))) (pow_ne_zero _ (inv_ne_zero h2))

theorem nativeReciprocalArch_cancels (K:Type) [Field K] [NumberField K] (s:ℂ) (hs:1<s.re) :
    nativeReciprocalArch K s*(1:Hecke K).factor s=1 := by
  have h1 := Gammaℝ_ne_zero_of_re_pos (show 0<s.re by linarith)
  have h2 := Gammaℝ_ne_zero_of_re_pos (s:=s+1) (by simp; linarith)
  rw [trivial_hecke_factor]
  unfold nativeReciprocalArch
  rw [Complex.exp_neg,inv_pow,inv_pow]
  field_simp [Complex.exp_ne_zero,h1,h2]

theorem nativeReciprocalArch_xi (K:Type) [Field K] [NumberField K]
    (ξ:ℂ→ℂ) (hξ:(1:Hecke K).IsXi 1 0 ξ) (s:ℂ) (hs:1<s.re) :
    nativeReciprocalArch K s*ξ s=s*(s-1)*dedekindZeta K s := by
  rw [actual_dedekind_xi_ordinary K ξ hξ s hs]
  calc
    _ = s*(s-1)*(nativeReciprocalArch K s*(1:Hecke K).factor s)*dedekindZeta K s := by ring
    _ = _ := by rw [nativeReciprocalArch_cancels K s hs,mul_one]

#print axioms nativeReciprocalArch_entire
#print axioms nativeReciprocalArch_nonreal
#print axioms nativeReciprocalArch_cancels
#print axioms nativeReciprocalArch_xi
end Nightfall.V21.Dedekind

```
## NativeZetaUniqueness
```lean
import NativePositiveZeta
import Mathlib.NumberTheory.LSeries.Injectivity

noncomputable section
open NumberField Complex Filter
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

theorem nativeDedekindSeriesSummable (K:Type) [Field K] [NumberField K] (s:ℂ) (hs:1<s.re) :
    LSeriesSummable (fun n:ℕ=>(Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I=n}:ℂ)) s := by
  have h := ((1:Hecke K).summable_term hs).hasSum.tsum_fiberwise Ideal.absNorm
  refine h.summable.congr (fun n=>?_ )
  rw [tsum_congr (g:=fun _=>((n:ℂ)^s)⁻¹),tsum_const,LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs),nsmul_eq_mul]
  · rfl
  rintro ⟨𝔞,rfl⟩
  by_cases z : 𝔞=⊥ <;> simp [term_apply,one_χ,z,ne_zero_of_one_lt_re hs]

theorem nativeDedekind_eq_of_real (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (h:∀ s:ℝ,1<s→dedekindZeta K (s:ℂ)=dedekindZeta L (s:ℂ)) :
    dedekindZeta K=dedekindZeta L := by
  unfold dedekindZeta
  let f (n:ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I=n}
  let g (n:ℕ) : ℂ := Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I=n}
  change LSeries f=LSeries g
  have hf : LSeries.abscissaOfAbsConv f<⊤ := by
    have hh := (nativeDedekindSeriesSummable K (2:ℂ) (by norm_num)).abscissaOfAbsConv_le
    exact hh.trans_lt (by simp)
  have hg : LSeries.abscissaOfAbsConv g<⊤ := by
    have hh := (nativeDedekindSeriesSummable L (2:ℂ) (by norm_num)).abscissaOfAbsConv_le
    exact hh.trans_lt (by simp)
  apply (LSeries_eq_iff_of_abscissaOfAbsConv_lt_top hf hg).2
  intro n hn
  apply LSeries.eq_of_LSeries_eventually_eq hf hg _ hn
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  exact h s hs

#print axioms nativeDedekindSeriesSummable
#print axioms nativeDedekind_eq_of_real
end Nightfall.V21.Dedekind

```
## NativeEulerIdentity
```lean
import EulerFactorPolynomial
import NativePositiveZeta
import NativeReciprocalArch
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open NumberField Complex Filter Set
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped Topology
namespace Nightfall.V21.Dedekind

theorem entire_eq_of_real_gt_one (F G:ℂ→ℂ) (hF:Differentiable ℂ F) (hG:Differentiable ℂ G)
    (h:∀ s:ℝ,1<s→F (s:ℂ)=G (s:ℂ)) : F=G := by
  have hT : Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[>] (2:ℝ)) (𝓝[≠] (2:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 2<s := hs
    intro h
    apply hs'.ne'
    exact_mod_cast (Set.mem_singleton_iff.mp h)
  have hfreq : ∃ᶠ s:ℝ in 𝓝[>] (2:ℝ),F (s:ℂ)=G (s:ℂ) := by
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h s (by have hs':2<s:=hs; linarith)
  apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG) (z₀:=(2:ℂ))
  by_contra hneg
  exact hfreq (hT.eventually (not_frequently.mp hneg))

theorem native_residual_euler_real_relation (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (S:Finset Nat.Primes)
    (hmatch:∀ p:Nat.Primes,p∉S→∀ j:ℕ,0<j→nativeDedekindLogCoeff K ((p:ℕ)^j)=nativeDedekindLogCoeff L ((p:ℕ)^j))
    (s:ℝ) (hs:1<s) :
    let A := nativeEulerData K S
    let B := nativeEulerData L S
    EulerProduct (A-B) (s:ℂ)*dedekindZeta K (s:ℂ)=
    EulerProduct (B-A) (s:ℂ)*dedekindZeta L (s:ℂ) := by
  classical
  let A := nativeEulerData K S
  let B := nativeEulerData L S
  have hh := native_finite_euler_log_correction K L S hmatch s hs
  have hlogs : (∑ p∈S, ((∑ v∈actualPrimesAbove K p p.prop,-Real.log (1-((p:ℝ)^(-s))^(actualResidueDegree K p v))) -
       (∑ v∈actualPrimesAbove L p p.prop,-Real.log (1-((p:ℝ)^(-s))^(actualResidueDegree L p v))))) =
       -EulerLogSum A s+EulerLogSum B s := by
    rw [nativeEulerData_log K S s,nativeEulerData_log L S s]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_neg_distrib]
    ring
  rw [hlogs] at hh
  have hAK : EulerLogSum (A-B) s+EulerLogSum (A∩B) s=EulerLogSum A s := by
    rw [← EulerLogSum_add,Multiset.sub_add_inter]
  have hBL : EulerLogSum (B-A) s+EulerLogSum (A∩B) s=EulerLogSum B s := by
    rw [← EulerLogSum_add,Multiset.inter_comm A B,Multiset.sub_add_inter]
  have he : EulerLogSum (A-B) s+Real.log ‖dedekindZeta K (s:ℂ)‖ =
      EulerLogSum (B-A) s+Real.log ‖dedekindZeta L (s:ℂ)‖ := by linarith
  have hK := native_dedekindZeta_positive_real K s hs
  have hL := native_dedekindZeta_positive_real L s hs
  have hAKpos : ∀ a∈A-B,0<a.2 := fun a ha=>nativeEulerData_degree_pos K S a (Multiset.mem_of_le (Multiset.sub_le_self ..) ha)
  have hBLpos : ∀ a∈B-A,0<a.2 := fun a ha=>nativeEulerData_degree_pos L S a (Multiset.mem_of_le (Multiset.sub_le_self ..) ha)
  have he' := congrArg Real.exp he
  rw [Real.exp_add,Real.exp_add,Real.exp_log hK.2,Real.exp_log hL.2] at he'
  change EulerProduct (A-B) (s:ℂ)*dedekindZeta K (s:ℂ)=EulerProduct (B-A) (s:ℂ)*dedekindZeta L (s:ℂ)
  rw [EulerProduct_real_log _ hAKpos s (by linarith),EulerProduct_real_log _ hBLpos s (by linarith),hK.1,hL.1]
  exact_mod_cast he'

theorem native_residual_entire_relation (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ξK ξL:ℂ→ℂ) (hξK:(1:Hecke K).IsXi 1 0 ξK) (hξL:(1:Hecke L).IsXi 1 0 ξL)
    (S:Finset Nat.Primes)
    (hmatch:∀ p:Nat.Primes,p∉S→∀ j:ℕ,0<j→nativeDedekindLogCoeff K ((p:ℕ)^j)=nativeDedekindLogCoeff L ((p:ℕ)^j)) :
    ∀ s:ℂ,
      EulerProduct (nativeEulerData K S-nativeEulerData L S) s*(nativeReciprocalArch K s*ξK s)=
      EulerProduct (nativeEulerData L S-nativeEulerData K S) s*(nativeReciprocalArch L s*ξL s) := by
  classical
  let A := nativeEulerData K S
  let B := nativeEulerData L S
  let F (s:ℂ) := EulerProduct (A-B) s*(nativeReciprocalArch K s*ξK s)
  let G (s:ℂ) := EulerProduct (B-A) s*(nativeReciprocalArch L s*ξL s)
  have hF : Differentiable ℂ F := (EulerProduct_entire _).mul ((nativeReciprocalArch_entire K).mul hξK.entire)
  have hG : Differentiable ℂ G := (EulerProduct_entire _).mul ((nativeReciprocalArch_entire L).mul hξL.entire)
  have he : F=G := entire_eq_of_real_gt_one F G hF hG (fun s hs=>by
    have hsc : 1<(s:ℂ).re := by simpa
    have h := native_residual_euler_real_relation K L S hmatch s hs
    dsimp only at h
    unfold F G
    rw [nativeReciprocalArch_xi K ξK hξK _ hsc,nativeReciprocalArch_xi L ξL hξL _ hsc]
    calc
      _ = (s:ℂ)*((s:ℂ)-1)*(EulerProduct (A-B) (s:ℂ)*dedekindZeta K (s:ℂ)) := by ring
      _ = _ := by rw [h]; ring)
  exact congrFun he

#print axioms entire_eq_of_real_gt_one
#print axioms native_residual_euler_real_relation
#print axioms native_residual_entire_relation
end Nightfall.V21.Dedekind

```
## EulerRootIsolation
```lean
import EulerFactorPolynomial
import PrimeLogIsolation

noncomputable section
open Complex Finset
open Nightfall.V21.Native
namespace Nightfall.V21.Dedekind

def EulerRoot (p:Nat.Primes) (d:ℕ) : ℂ :=
  -(2*Real.pi:ℂ)*Complex.I/((d:ℂ)*(Real.log (p.val:ℝ):ℂ))

theorem EulerRoot_re_im (p:Nat.Primes) (d:ℕ) (hd:0<d) :
    (EulerRoot p d).re=0 ∧ (EulerRoot p d).im≠0 := by
  have hp : 0<Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  unfold EulerRoot
  have he : ((d:ℂ)*(Real.log (p.val:ℝ):ℂ))=((d*Real.log (p.val:ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.div_ofReal_re,Complex.div_ofReal_im]
  simp [Complex.mul_re,Complex.mul_im]
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨hd.ne',p.prop.ne_zero,p.prop.ne_one,?_⟩
  have hh : 0≤(p.val:ℝ) := by positivity
  intro h; linarith

/-- At the primitive imaginary root of a p-factor of degree d,
    every other vanishing prime factor belongs to p and has degree
    a positive multiple of d. This is prime logarithm independence,
    not a zero distribution assumption. -/
theorem EulerFactor_root_only (p q:Nat.Primes) (d e:ℕ) (hd:0<d) (he:0<e)
    (h:EulerFactor (q,e) (EulerRoot p d)=0) : p=q ∧ d∣e := by
  classical
  have hp : 0<Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hq : 0<Real.log (q.val:ℝ) := Real.log_pos (by exact_mod_cast q.prop.one_lt)
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (0:ℝ)<e := by exact_mod_cast he
  unfold EulerFactor at h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
  change -(e:ℂ)*(Real.log (q.val:ℝ):ℂ)*EulerRoot p d = _ at hn
  unfold EulerRoot at hn
  have hden : (d:ℂ)*(Real.log (p.val:ℝ):ℂ)≠0 := by
    exact mul_ne_zero (by exact_mod_cast hd.ne') (Complex.ofReal_ne_zero.mpr hp.ne')
  have hmul := congrArg (fun x:ℂ=>x*((d:ℂ)*(Real.log (p.val:ℝ):ℂ))) hn
  have hc : -(e:ℂ)*(Real.log (q.val:ℝ):ℂ)*(-(2*Real.pi:ℂ)*Complex.I/((d:ℂ)*(Real.log (p.val:ℝ):ℂ)))*((d:ℂ)*(Real.log (p.val:ℝ):ℂ)) =
      (e:ℂ)*(Real.log (q.val:ℝ):ℂ)*(2*Real.pi*Complex.I) := by
    rw [mul_assoc,div_mul_cancel₀ _ hden]
    ring
  change -(e:ℂ)*(Real.log (q.val:ℝ):ℂ)*(-(2*Real.pi:ℂ)*Complex.I/((d:ℂ)*(Real.log (p.val:ℝ):ℂ)))*((d:ℂ)*(Real.log (p.val:ℝ):ℂ)) = _ at hmul
  rw [hc] at hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.natCast_im,Complex.natCast_re,Complex.intCast_im,Complex.intCast_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at him
  norm_num at him
  have hlog : (e:ℝ)*Real.log (q.val:ℝ)=(n:ℝ)*(d:ℝ)*Real.log (p.val:ℝ) := by
    apply mul_right_cancel₀ (show (2*Real.pi:ℝ)≠0 by positivity)
    convert him using 1 <;> ring
  have hpq : p=q := by
    by_contra hne
    let z : Nat.Primes→ℤ := fun r=>if r=q then (e:ℤ) else if r=p then -n*(d:ℤ) else 0
    have hsum : ∑ r∈({p,q}:Finset Nat.Primes),(z r:ℝ)*Real.log (r:ℕ)=0 := by
      rw [Finset.sum_pair hne]
      simp [z,hne,Ne.symm hne]
      linarith [hlog]
    have hz := prime_log_integer_independent {p,q} z hsum q (by simp)
    simp [z,he.ne'] at hz
  subst q
  have hn' : (e:ℝ)=(n:ℝ)*(d:ℝ) := mul_right_cancel₀ hp.ne' (by simpa [mul_assoc] using hlog)
  have hn0 : 0≤n := by
    by_contra! h
    have h' : (n:ℝ)<0 := by exact_mod_cast h
    have hh := mul_neg_of_neg_of_pos h' hd'
    linarith
  have hnEq : (e:ℤ)=n*(d:ℤ) := by exact_mod_cast hn'
  refine ⟨rfl,⟨n.toNat,?_⟩⟩
  have hncast : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn0
  exact_mod_cast (show (e:ℤ)=(d:ℤ)*(n.toNat:ℤ) by rw [hncast,mul_comm]; exact hnEq)

theorem EulerFactor_root_self (p:Nat.Primes) (d:ℕ) (hd:0<d) :
    EulerFactor (p,d) (EulerRoot p d)=0 := by
  have hp : 0<Real.log (p.val:ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hden : (d:ℂ)*(Real.log (p.val:ℝ):ℂ)≠0 :=
    mul_ne_zero (by exact_mod_cast hd.ne') (Complex.ofReal_ne_zero.mpr hp.ne')
  unfold EulerFactor EulerRoot
  have heq : -(d:ℂ)*(Real.log (p.val:ℝ):ℂ)*(-(2*Real.pi:ℂ)*I/((d:ℂ)*(Real.log (p.val:ℝ):ℂ))) =
      2*Real.pi*I := by
    rw [show -(d:ℂ)*(Real.log (p.val:ℝ):ℂ) = -((d:ℂ)*(Real.log (p.val:ℝ):ℂ)) by ring,neg_mul,
        mul_comm ((d:ℂ)*(Real.log (p.val:ℝ):ℂ)),div_mul_cancel₀ _ hden]
    ring
  change 1-Complex.exp (-(d:ℂ)*(Real.log (p.val:ℝ):ℂ)*(-(2*Real.pi:ℂ)*I/((d:ℂ)*(Real.log (p.val:ℝ):ℂ))))=0
  rw [heq,Complex.exp_two_pi_mul_I,sub_self]

#print axioms EulerRoot_re_im
#print axioms EulerFactor_root_only
#print axioms EulerFactor_root_self
end Nightfall.V21.Dedekind

```
## NativeEulerElimination
```lean
import NativeEulerIdentity
import EulerRootIsolation
import NativeZetaUniqueness
import DedekindPowerContrast

noncomputable section
open NumberField Complex Finset Filter
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
namespace Nightfall.V21.Dedekind

/-- Disjoint finite products of positive-degree prime factors cannot be
    equal up to nonvanishing factors on the imaginary axis. Choose the
    largest remaining degree and its primitive imaginary root. -/
theorem residualEuler_empty (A B:Multiset EulerDatum) (hA:∀ a∈A,0<a.2) (hB:∀ b∈B,0<b.2)
    (hdis:∀ a∈A,a∉B) (F G:ℂ→ℂ)
    (hF:∀ s:ℂ,s.re=0→s.im≠0→F s≠0)
    (hG:∀ s:ℂ,s.re=0→s.im≠0→G s≠0)
    (hrel:∀ s:ℂ,EulerProduct A s*F s=EulerProduct B s*G s) : A=0 ∧ B=0 := by
  classical
  by_contra! hn
  have hne : A+B≠0 := by
    intro h
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add,Multiset.card_zero] at hc
    have hA0 : A=0 ∧ B=0 := ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩
    exact hn hA0.1 hA0.2
  let W := (A+B).toFinset.image Prod.snd
  have hW : W.Nonempty := by
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨a.2,mem_image_of_mem _ (Multiset.mem_toFinset.mpr ha)⟩
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.max'_mem W hW)
  have ha' : a∈A+B := Multiset.mem_toFinset.mp ha
  have hmax (b:EulerDatum) (hb:b∈A+B) : b.2≤a.2 := by
    rw [he]
    exact Finset.le_max' W _ (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hb))
  have ha0 : 0<a.2 := by
    rcases Multiset.mem_add.mp ha' with h|h
    · exact hA a h
    · exact hB a h
  let s := EulerRoot a.1 a.2
  have hsi := EulerRoot_re_im a.1 a.2 ha0
  have hself : EulerFactor a s=0 := by simpa [s] using EulerFactor_root_self a.1 a.2 ha0
  have hroot (b:EulerDatum) (hb:b∈A+B) (hz:EulerFactor b s=0) : b=a := by
    have hb0 : 0<b.2 := by
      rcases Multiset.mem_add.mp hb with h|h
      · exact hA b h
      · exact hB b h
    obtain ⟨hp,hd⟩ := EulerFactor_root_only a.1 b.1 a.2 b.2 ha0 hb0 (by simpa [s] using hz)
    exact Prod.ext hp.symm (Nat.le_antisymm (hmax b hb) (Nat.le_of_dvd hb0 hd))
  rcases Multiset.mem_add.mp ha' with haA|haB
  · have hzero : EulerProduct A s=0 := by
      unfold EulerProduct
      exact Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨a,haA,hself⟩)
    have hnz : EulerProduct B s≠0 := by
      unfold EulerProduct
      apply Multiset.prod_ne_zero
      intro hb
      obtain ⟨b,hb,hz⟩ := Multiset.mem_map.mp hb
      rw [hroot b (Multiset.mem_add.mpr (Or.inr hb)) hz] at hb
      exact hdis a haA hb
    have h := hrel s
    rw [hzero,zero_mul] at h
    exact (mul_ne_zero hnz (hG s hsi.1 hsi.2)) h.symm
  · have hzero : EulerProduct B s=0 := by
      unfold EulerProduct
      exact Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨a,haB,hself⟩)
    have hnz : EulerProduct A s≠0 := by
      unfold EulerProduct
      apply Multiset.prod_ne_zero
      intro hb
      obtain ⟨b,hb,hz⟩ := Multiset.mem_map.mp hb
      rw [hroot b (Multiset.mem_add.mpr (Or.inl hb)) hz] at hb
      exact hdis a hb haB
    have h := hrel s
    rw [hzero,zero_mul] at h
    exact (mul_ne_zero hnz (hF s hsi.1 hsi.2)) h

theorem native_equal_outside_finite_bad_set (K L:Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (S:Finset Nat.Primes)
    (hmatch:∀ p:Nat.Primes,p∉S→∀ j:ℕ,0<j→nativeDedekindLogCoeff K ((p:ℕ)^j)=nativeDedekindLogCoeff L ((p:ℕ)^j)) :
    dedekindZeta K=dedekindZeta L := by
  classical
  obtain ⟨ξK,hξK⟩ := actual_dedekind_xi_exists K
  obtain ⟨ξL,hξL⟩ := actual_dedekind_xi_exists L
  let A := nativeEulerData K S
  let B := nativeEulerData L S
  have hA : ∀ a∈A-B,0<a.2 := fun a ha=>nativeEulerData_degree_pos K S a (Multiset.mem_of_le (Multiset.sub_le_self ..) ha)
  have hB : ∀ b∈B-A,0<b.2 := fun b hb=>nativeEulerData_degree_pos L S b (Multiset.mem_of_le (Multiset.sub_le_self ..) hb)
  have hdis (a:EulerDatum) (ha:a∈A-B) : a∉B-A := by
    intro hb
    rw [← Multiset.count_pos,Multiset.count_sub] at ha hb
    omega
  let F (s:ℂ) := nativeReciprocalArch K s*ξK s
  let G (s:ℂ) := nativeReciprocalArch L s*ξL s
  have hF (s:ℂ) (hr:s.re=0) (hi:s.im≠0) : F s≠0 := by
    refine mul_ne_zero (nativeReciprocalArch_nonreal K s hi) ?_
    intro h
    have hh := (actual_dedekind_xi_zero_strict_strip K ξK hξK s h).1
    linarith
  have hG (s:ℂ) (hr:s.re=0) (hi:s.im≠0) : G s≠0 := by
    refine mul_ne_zero (nativeReciprocalArch_nonreal L s hi) ?_
    intro h
    have hh := (actual_dedekind_xi_zero_strict_strip L ξL hξL s h).1
    linarith
  have hh := residualEuler_empty (A-B) (B-A) hA hB hdis F G hF hG
    (native_residual_entire_relation K L ξK ξL hξK hξL S hmatch)
  apply nativeDedekind_eq_of_real
  intro s hs
  have h := native_residual_euler_real_relation K L S hmatch s hs
  change EulerProduct (A-B) (s:ℂ)*dedekindZeta K (s:ℂ)=EulerProduct (B-A) (s:ℂ)*dedekindZeta L (s:ℂ) at h
  rw [hh.1,hh.2] at h
  simpa [EulerProduct] using h

#print axioms residualEuler_empty
#print axioms native_equal_outside_finite_bad_set
end Nightfall.V21.Dedekind

```
## NativeUnequalZeta
```lean
import NativeEulerElimination
import NativeLoglogUnramified

noncomputable section
open NumberField Filter Finset
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped Topology
namespace Nightfall.V21.Dedekind

theorem unequal_zeta_has_good_power
    (K L:IntermediateField ℚ Qbar) [NumberField K] [NumberField L]
    (hne:dedekindZeta K≠dedekindZeta L) :
    ∃ p j:ℕ,p.Prime ∧ 0<j ∧ inertia p≤K.fixingSubgroup ∧ inertia p≤L.fixingSubgroup ∧
      nativeDedekindLogCoeff K (p^j)≠nativeDedekindLogCoeff L (p^j) := by
  classical
  have hf : ∀ᶠ p : Nat.Primes in cofinite, inertia p ≤ K.fixingSubgroup :=
    (eventually_primes_iff (Q := fun p => inertia p ≤ K.fixingSubgroup)).2
      (eventually_inertia_le K)
  have hg : ∀ᶠ p : Nat.Primes in cofinite, inertia p ≤ L.fixingSubgroup :=
    (eventually_primes_iff (Q := fun p => inertia p ≤ L.fixingSubgroup)).2
      (eventually_inertia_le L)
  have hfin : {p:Nat.Primes | ¬(inertia p≤K.fixingSubgroup ∧ inertia p≤L.fixingSubgroup)}.Finite :=
    Filter.eventually_cofinite.1 (hf.and hg)
  let S:=hfin.toFinset
  by_contra! hw
  apply hne
  apply native_equal_outside_finite_bad_set K L S
  intro p hp j hj
  have hgood : inertia p≤K.fixingSubgroup ∧ inertia p≤L.fixingSubgroup := by
    by_contra h
    exact hp (by simpa [S] using h)
  exact hw p.val j p.prop hj hgood.1 hgood.2

/-- Unconditional main Dedekind endpoint: unequal actual ordinary zeta
    functions of equal degree force positive and negative complex-zero
    multiplicity excess, each proportional to log log U, in every
    sufficiently high window of width proportional to log log U. -/
theorem native_unequal_zeta_loglog_both
    (K L:IntermediateField ℚ Qbar) [NumberField K] [NumberField L]
    (hd:Module.finrank ℚ K=Module.finrank ℚ L)
    (hne:dedekindZeta K≠dedekindZeta L) :
    ∃ ξK ξL:ℂ→ℂ,(1:Hecke K).IsXi 1 0 ξK ∧ (1:Hecke L).IsXi 1 0 ξL ∧
    ∃ A>0, ∃ c>0, ∀ᶠ U:ℝ in atTop, ∃ WK WL:Finset ℂ,
      (∀ z∈WK, |z.im-U|<A*Real.log (Real.log U)) ∧
      (∀ z∈WL, |z.im-U|<A*Real.log (Real.log U)) ∧
      c*Real.log (Real.log U) ≤ ∑ z∈WK,
        max (((MeromorphicOn.divisor ξK Set.univ) z:ℝ)-((MeromorphicOn.divisor ξL Set.univ) z:ℝ)) 0 ∧
      c*Real.log (Real.log U) ≤ ∑ z∈WL,
        max (((MeromorphicOn.divisor ξL Set.univ) z:ℝ)-((MeromorphicOn.divisor ξK Set.univ) z:ℝ)) 0 := by
  obtain ⟨ξK,hξK⟩ := actual_dedekind_xi_exists K
  obtain ⟨ξL,hξL⟩ := actual_dedekind_xi_exists L
  obtain ⟨p,j,hp,hj,hK,hL,hneq⟩ := unequal_zeta_has_good_power K L hne
  exact ⟨ξK,ξL,hξK,hξL,native_loglog_both_excess_one_power K L hd ξK ξL hξK hξL hp hj hK hL hneq⟩

#print axioms unequal_zeta_has_good_power
#print axioms native_unequal_zeta_loglog_both
end Nightfall.V21.Dedekind

```
