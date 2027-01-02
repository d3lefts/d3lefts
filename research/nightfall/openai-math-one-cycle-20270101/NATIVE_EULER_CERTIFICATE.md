# NIGHTFALL v21: Native ordinary Euler bridge

## Exact mathematical contribution

For each genuine number field K, write c_K(n) for the real part of
GLN's native trivial Hecke logarithmic coefficient. On the actual
positive real half-line s>1:

    log |zeta_K(s)| = sum_{n>=1} c_K(n)n^{-s},
    |log |zeta_K(s)| - sum_{p prime} c_K(p)p^{-s}| <= [K:Q].

This uses the actual Mathlib Dedekind zeta and GLN's exact prime-power
coefficients. The proof obtains |k c_K(p^k)| <= [K:Q], including all
ramified primes, and reindexes the absolutely convergent series using
the canonical rational-prime-power decomposition. The tail is dominated
by an explicit telescoping series over every integer >=2. No Chebotarev,
RH, nonvanishing hypothesis or density estimate is introduced.

Moreover c_K(p) equals the number of integral ideals of absolute norm p.
The second important bridge is an exact fixed-point decomposition:
for ANY group acting on a finite set, the fixed points of an element
are in bijection with the disjoint union of fixed points on the
stabilizer quotients of its orbits. Surjective group pullback preserves
the orbit relation and orbit count exactly. These are the orbit fields
needed for the signed square-character argument.

## Verification and scope

Upstream GLN 9924a353b78b2920c20fdf585ae0e302d6206451; Lean 4.34.1,
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The theorem
trivial_series_eq_dedekind reproduces GLN's existing one_series proof
against the smaller EulerProduct import cone, with attribution, and is
not counted as a new theorem.

The main advance is the removal of the exact ordinary log Euler
identity and its higher-power error from the v21 hypotheses. The
remaining arithmetic input is the finite orbit fields' first-prime
character identity and treatment of the finite exceptional primes;
GLN's actual Foundations/Motives/Conductors/EulerFactors.lean,
mangoldt_field, supplies the unramified identity from native
Frobenius and inertia. The classical global contour explicit formula
and full compact filter construction are not yet end-to-end certified.

## Independent verification on 2027-01-02

ActualEulerSplit, OrbitFixed, Pullback and NativeEuler all passed independent leanchecker (exit 0). 12 new named theorem endpoints (excluding the upstream copy) use only standard axioms. Together with preceding 101, this yields 113 audited endpoints. The native orbit field and signed menu modules were separately compiled later; they are not included in this checkpoint.

## ActualEulerSplit.lean

```lean
import OrbitEulerBridge
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries

open Finset Filter
open scoped BigOperators
namespace Nightfall.V21.Dedekind

/-- Exact rational-prime decomposition of any absolutely convergent ordinary
    logarithmic Euler series, with a uniform higher-power tail bound. -/
theorem ordinary_log_euler_split (c : ℕ → ℝ) (D s : ℝ)
    (hD : 0 ≤ D) (hs : 1 < s)
    (hzero : ∀ n, ¬ IsPrimePow n → c n = 0)
    (hb : ∀ p k : ℕ, p.Prime → 0 < k → (k:ℝ)*|c (p^k)| ≤ D)
    (hsum : Summable (fun n : ℕ => c n/(n:ℝ)^s)) :
    |(∑' n : ℕ, c n/(n:ℝ)^s) -
      (∑' p : Nat.Primes, c p/(p:ℕ)^s)| ≤ D := by
  classical
  let f : ℕ → ℝ := fun n => c n/(n:ℝ)^s
  have hsupport : Function.support f ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by simp [f,hzero n h])
  have heq := tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers hsum hsupport
  change |(∑' n, f n) - (∑' p : Nat.Primes, f p)| ≤ D
  rw [heq, add_sub_cancel_left]
  let b : ℕ → ℕ → ℝ := fun n k => if (n+2).Prime then
    ((k:ℝ)+2)*c ((n+2)^(k+2)) else 0
  have hbound (n k : ℕ) : |b n k| ≤ D := by
    unfold b
    split_ifs with hp
    · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+2)]
      simpa [Nat.cast_add] using hb (n+2) (k+2) hp (by omega)
    · simpa using hD
  have htail := signed_euler_tail_bound b D s hD hs.le hbound
  let e : Nat.Primes → ℕ := fun p => (p:ℕ)-2
  have he : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    have hp := p.prop.two_le
    have hq := q.prop.two_le
    change (p:ℕ)-2 = (q:ℕ)-2 at h
    omega
  let g : ℕ → ℝ := fun n => ∑' k : ℕ,
    b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))
  have hgs : Function.support g ⊆ Set.range e := by
    intro n hn
    by_contra nh
    have hp : ¬(n+2).Prime := by
      intro hp
      apply nh
      exact ⟨⟨n+2,hp⟩,by simp [e]⟩
    exact hn (by simp [g,b,hp])
  have hreindex := he.tsum_eq (f := g) hgs
  have hmatch (p : Nat.Primes) : g (e p) = ∑' k : ℕ, f ((p:ℕ)^(k+2)) := by
    have hp : 2 ≤ (p:ℕ) := p.prop.two_le
    have hpe : e p + 2 = (p:ℕ) := by dsimp [e]; omega
    have hpec : (e p:ℝ)+2 = ((p:ℕ):ℝ) := by exact_mod_cast hpe
    apply tsum_congr
    intro k
    simp only [b, hpe, p.prop, if_true, f, hpec]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ ((p:ℕ):ℝ))]
    push_cast
    field_simp [show (k:ℝ)+2 ≠ 0 by positivity]
  calc
    |∑' p : Nat.Primes, ∑' k : ℕ, f ((p:ℕ)^(k+2))| =
        |∑' p : Nat.Primes, g (e p)| := by simp_rw [hmatch]
    _ = |∑' n, g n| := congrArg abs hreindex
    _ ≤ D := htail

#print axioms ordinary_log_euler_split
end Nightfall.V21.Dedekind

```

## OrbitFixed.lean

```lean
import BurnsideBridge

open MulAction Finset
namespace Nightfall.V21.Dedekind

variable (G X : Type*) [Group G] [MulAction G X] [Finite X]

/-- Each fixed point lies in exactly one orbit, and the orbit-stabilizer
    correspondence preserves the fixed-point count, not just the degree. -/
noncomputable def orbitFixedEquiv (g : G) :
    fixedBy X g ≃ Σ o : orbitRel.Quotient G X,
      fixedBy (G ⧸ stabilizer G o.out) g := by
  classical
  let e (o : orbitRel.Quotient G X) :
      orbit G o.out ≃ G ⧸ stabilizer G o.out :=
    orbitEquivQuotientStabilizer G _
  have he (o : orbitRel.Quotient G X) (q : G ⧸ stabilizer G o.out) :
      (((e o).symm (g • q)):X) = g • (((e o).symm q):X) :=
    ofQuotientStabilizer_smul G o.out g q
  let f : X ≃ Σ o : orbitRel.Quotient G X, G ⧸ stabilizer G o.out :=
    selfEquivSigmaOrbitsQuotientStabilizer G X
  have hval (q : Σ o : orbitRel.Quotient G X, G ⧸ stabilizer G o.out) :
      f.symm q = ((e q.1).symm q.2 : X) := rfl
  let ef : fixedBy X g ≃ {q : Σ o : orbitRel.Quotient G X,
      G ⧸ stabilizer G o.out // g • q.2 = q.2} :=
    Equiv.subtypeEquiv f (by
      intro x
      change g • x = x ↔ g • (f x).2 = (f x).2
      have hv := hval (f x)
      rw [f.symm_apply_apply] at hv
      constructor
      · intro hh
        apply (e (f x).1).symm.injective
        apply Subtype.ext
        rw [he, ← hv, hh]
      · intro hh
        calc
          g • x = g • (((e (f x).1).symm (f x).2):X) := congrArg (g • ·) hv
          _ = (((e (f x).1).symm (g • (f x).2)):X) := (he _ _).symm
          _ = x := (congrArg (fun q => ((e (f x).1).symm q : X)) hh).trans hv.symm)
  exact ef.trans {
    toFun := fun q => ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
    invFun := fun q => ⟨⟨q.1,q.2.1⟩,q.2.2⟩
    left_inv := fun q => by cases q; rfl
    right_inv := fun q => by cases q; rfl }

theorem orbit_fixedCount_sum [Fintype (orbitRel.Quotient G X)]
    [∀ o : orbitRel.Quotient G X, Finite (G ⧸ stabilizer G o.out)]
    (g : G) :
    fixedCount X g = ∑ o : orbitRel.Quotient G X,
      fixedCount (G ⧸ stabilizer G o.out) g := by
  classical
  letI (o : orbitRel.Quotient G X) : Fintype (fixedBy (G ⧸ stabilizer G o.out) g) :=
    Fintype.ofFinite _
  unfold fixedCount
  rw [Nat.card_congr (orbitFixedEquiv G X g), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card]

#print axioms orbitFixedEquiv
#print axioms orbit_fixedCount_sum
end Nightfall.V21.Dedekind

```

## Pullback.lean

```lean
import FrobeniusMenu
import OrbitFixed
import Mathlib.Algebra.Group.Action.Hom

open MulAction
namespace Nightfall.V21.Dedekind

/-- Pullback along a surjective group homomorphism preserves every orbit.
    Consequently it preserves the integer pole coefficient exactly. -/
theorem pullback_orbitRel {H G X : Type*} [Group H] [Group G]
    [MulAction G X] (π : H →* G) (hπ : Function.Surjective π) :
    @orbitRel H X _ (MulAction.compHom X π) = orbitRel G X := by
  ext x y
  change (∃ h : H, π h • y = x) ↔ ∃ g : G, g • y = x
  exact ⟨fun ⟨h,hh⟩ => ⟨π h,hh⟩, fun ⟨g,hg⟩ =>
    let ⟨h,hh⟩ := hπ g
    ⟨h,by simpa [hh] using hg⟩⟩

theorem pullback_orbitCount {H G X : Type*} [Group H] [Group G]
    [MulAction G X] [Finite X] (π : H →* G) (hπ : Function.Surjective π) :
    @orbitCount H X _ (MulAction.compHom X π) _ = orbitCount G X := by
  unfold orbitCount
  change Nat.card (Quotient (@orbitRel H X _ (MulAction.compHom X π))) =
    Nat.card (Quotient (orbitRel G X))
  rw [pullback_orbitRel π hπ]

#print axioms pullback_orbitRel
#print axioms pullback_orbitCount
end Nightfall.V21.Dedekind

```

## NativeEuler.lean

```lean
import GaussianModel.Foundations.Hecke.LFunctions.EulerProduct
import ActualEulerSplit

open NumberField Complex Filter
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped BigOperators
namespace Nightfall.V21.Dedekind

/-- The proof of GLN's upstream one_series theorem in Continuation.lean,
    reproduced here against the smaller original dependency cone. -/
theorem trivial_series_eq_dedekind (K : Type) [Field K] [NumberField K]
    {s : ℂ} (h : 1 < s.re) : (1 : Hecke K).series s = dedekindZeta K s := by
  refine (((1 : Hecke K).summable_term h).hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [tsum_congr (g := fun _ => ((n : ℂ) ^ s)⁻¹), tsum_const, LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h), nsmul_eq_mul]; rfl
  rintro ⟨𝔞, rfl⟩
  by_cases z : 𝔞 = ⊥ <;> simp [term_apply, one_χ, z, ne_zero_of_one_lt_re h]

/-- Actual GLN-native Euler logarithm of the actual Mathlib Dedekind
    zeta on the real half-line. Both equalities come from upstream GLN's
    native Hecke series theorems, not new analytical assumptions. -/
theorem actual_native_dedekind_log_series (K : Type) [Field K] [NumberField K]
    (s : ℝ) (hs : 1 < s) :
    Real.log ‖dedekindZeta K (s:ℂ)‖ =
      (LSeries ((1:Hecke K).logCoeff) (s:ℂ)).re := by
  have hsc : 1 < (s:ℂ).re := by simpa using hs
  rw [← (trivial_series_eq_dedekind K hsc), (1:Hecke K).series_eq_exp hsc,
    Complex.norm_exp, Real.log_exp]

/-- Exact ordinary positive-real Euler coefficient sequence, including
    the totalized n=0 term. -/
noncomputable def nativeDedekindLogCoeff (K : Type) [Field K] [NumberField K]
    (n : ℕ) : ℝ := ((1:Hecke K).logCoeff n).re

theorem actual_native_dedekind_log_tsum (K : Type) [Field K] [NumberField K]
    (s : ℝ) (hs : 1 < s) :
    Real.log ‖dedekindZeta K (s:ℂ)‖ =
      ∑' n : ℕ, nativeDedekindLogCoeff K n/(n:ℝ)^s := by
  have hsc : 1 < (s:ℂ).re := by simpa using hs
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) (s:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt hsc)
  rw [actual_native_dedekind_log_series K s hs]
  change (∑' n, LSeries.term ((1:Hecke K).logCoeff) (s:ℂ) n).re = _
  rw [Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hsc),
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), Complex.div_ofReal_re]
  rfl

/-- Actual GLN norm bound for the coefficient sequence, not a conjectured
    bound on a placeholder trace. -/
theorem nativeLogCoeff_abs_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    |nativeDedekindLogCoeff K n| ≤ Module.finrank ℚ K := by
  exact (Complex.abs_re_le_norm _).trans ((1:Hecke K).norm_logCoeff n)

/-- Actual prime-power coefficients with the exponent denominator removed.
    This is exactly the bounded trace magnitude required by the higher-power
    remainder theorem, for one genuine number field. -/
theorem nativePrimePower_scaled_bound (K : Type) [Field K] [NumberField K]
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (k:ℝ)*|nativeDedekindLogCoeff K (p^k)| ≤ Module.finrank ℚ K := by
  have h := (1:Hecke K).norm_mangoldt (p^k)
  rw [mangoldt, LSeries.logMul, ← Complex.natCast_log, norm_mul,
    Complex.norm_of_nonneg (Real.log_natCast_nonneg _),
    ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow] at h
  have hs := (Complex.abs_re_le_norm ((1:Hecke K).logCoeff (p^k)))
  have hp' : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hl : 0 < Real.log (p:ℝ) := Real.log_pos hp'
  refine le_of_mul_le_mul_left ?_ hl
  calc
    Real.log (p:ℝ)*((k:ℝ)*|nativeDedekindLogCoeff K (p^k)|) ≤
      (k:ℝ)*Real.log (p:ℝ)*‖(1:Hecke K).logCoeff (p^k)‖ := by
      unfold nativeDedekindLogCoeff
      have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg k) hl.le)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ht
    _ ≤ _ := h

/-- The actual log coefficients are supported on rational prime powers. -/
theorem nativeLogCoeff_support (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : ¬ IsPrimePow n) : nativeDedekindLogCoeff K n = 0 := by
  have hempty : GaussianFoundations.HeckeCharacters₂.powers K n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hn
    rw [← GaussianFoundations.HeckeCharacters₂.mem_powers.mp hx]
    exact (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero
  simp [nativeDedekindLogCoeff, logCoeff, hempty]

/-- At a rational prime p, the actual logarithmic coefficient is precisely
    the number of integral ideals of absolute norm p. -/
theorem nativeLogCoeff_prime_card (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    nativeDedekindLogCoeff K p =
      (ofNorm K p).card := by
  have h := (1:Hecke K).mangoldt_prime hp
  rw [mangoldt, LSeries.logMul, ← Complex.natCast_log] at h
  have hl : (Real.log (p:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hc := mul_left_cancel₀ hl h
  unfold nativeDedekindLogCoeff
  rw [hc, coeff]
  have hone (I : Ideal (𝓞 K)) (hI : I ∈ ofNorm K p) :
      (1:Hecke K).χ I = 1 := by
    apply one_χ
    intro hz
    have hn := mem_ofNorm.mp hI
    rw [hz, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  rw [Finset.sum_congr rfl hone]
  simp

/-- Exact, unconditional prime-truncated log estimate for the genuine
    Dedekind zeta, uniform all the way to the pole at one. -/
theorem nativeDedekind_prime_log_error (K : Type) [Field K] [NumberField K]
    (s : ℝ) (hs : 1 < s) :
    |Real.log ‖dedekindZeta K (s:ℂ)‖ -
      (∑' p : Nat.Primes, nativeDedekindLogCoeff K p/(p:ℕ)^s)| ≤ Module.finrank ℚ K := by
  rw [actual_native_dedekind_log_tsum K s hs]
  apply ordinary_log_euler_split (nativeDedekindLogCoeff K) _ s (by positivity) hs
    (nativeLogCoeff_support K) (fun p k hp hk => nativePrimePower_scaled_bound K hp hk)
  have hsc : 1 < (s:ℂ).re := by simpa using hs
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) (s:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt hsc)
  have hr := (Complex.hasSum_re hsum.hasSum).summable
  refine hr.congr (fun n => ?_)
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hsc),
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), Complex.div_ofReal_re]
  rfl

#print axioms nativeLogCoeff_support
#print axioms nativeLogCoeff_prime_card
#print axioms nativeDedekind_prime_log_error

#print axioms actual_native_dedekind_log_series
#print axioms actual_native_dedekind_log_tsum
#print axioms nativeLogCoeff_abs_bound
#print axioms nativePrimePower_scaled_bound
end Nightfall.V21.Dedekind

```

## Replay

Use earlier DEDEKIND_ORBIT_EULER_BRIDGE.md proof modules and pinned GLN 9924a353b78b2920c20fdf585ae0e302d6206451. Build these four modules in the listed order with the pinned native Lean and Mathlib, with GLN EulerProduct dependency compiled. Run leanchecker on each target.
