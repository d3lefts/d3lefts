# NIGHTFALL v21 — native Dedekind prime contrast, kernel certificate

January 2, 2027 UTC. Lean 4.34.1, GLN commit 9924a353b78b2920c20fdf585ae0e302d6206451, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Continuation of [the native Euler certificate](NATIVE_EULER_CERTIFICATE.md) and [the orbit-Euler bridge](DEDEKIND_ORBIT_EULER_BRIDGE.md).

## Arithmetic endpoint

For actual intermediate number fields F,E of the algebraic closure of Q, let c_F(n),c_E(n) be the real ordinary logarithmic coefficients of their genuine Dedekind zeta functions as identified in the native Euler certificate. If their absolute-Galois permutation characters differ, then for every real L there is a finite set P of genuine rational primes unramified in both such that

    L < sum_{p in P} |c_F(p)-c_E(p)| log(p)/(p+1).

There is also a directly usable unconditional certificate: one unequal c_F(p^j),c_E(p^j) at any one common unramified prime p and any positive integer j already forces the above conclusion. This uses the exact native GLN Frobenius fixed-point formula j c_F(p^j) = # Fix(Frob_p^j on GalQ / Fix(F)), not a hypothesized prime distribution or an unidentified trace sequence.

The proof constructs the actual number fields of the three signed orbit sums X×X + Y×Y − 2 X×Y, by open stabilizers and the infinite Galois correspondence. Their total signed pole multiplicity is positive by Burnside on the finite permutation image. Every good prime contributes the square of the actual character difference. The finite exceptional-prime contributions and all higher prime powers are bounded uniformly, using the genuine class-number residue and exact ordinary log Euler product. No Chebotarev, GRH, density premise, or assumed Euler expansion remains. The final menu excludes every bad prime.

## Scope

This closes the arithmetic finite-prime signal needed by v21 for distinct permutation characters, and for an explicit unramified prime-power witness. The classical arithmetic-equivalence implication from unequal Dedekind zeta functions to distinct permutation characters (including ramified Euler factors) is still not formalized here. Nor is the full explicit-formula/compact-filter passage to short-window zero counts, nor arbitrary-rank automorphic fourth moments. This is not a new RH proof or global priority claim.

## Independent verification

All six new modules and the audit module passed independent leanchecker exit 0. The audit prints 19 named endpoints; DedekindPowerContrast prints two additional endpoints. Every printed theorem has only propext, Classical.choice, Quot.sound. Together with the preceding 113 endpoints, the combined checkpoint has 134 named certified endpoints (not necessarily 134 novel results). The actual complete Dedekind-prime contrast has no assumed Euler or density premise.


### native-prime-audit.log

```text
'Nightfall.V21.Dedekind.actual_open_subgroup_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_open_subgroup_fixing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_logCoeff_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_orbit_logCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.nativeSignedPrime_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_prime_term_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_finite_prime_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.arbitrary_group_orbit_pole_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.orbitField_numberField' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.orbitField_prime_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.product_stabilizer_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.product_stabilizer_inertia' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.arbitrary_fixedCount_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_galois_orbit_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.quotient_stabilizer_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.quotient_stabilizer_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.normal_le_quotient_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.trim_prime_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_dedekind_prime_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]

```

### dedekind-power-build2.log

```text
'Nightfall.V21.Dedekind.native_logCoeff_frobenius_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.native_dedekind_contrast_from_one_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## NativeOrbitField.lean

```lean
import GaussianModel.Foundations.Motives.Conductors.EulerFactors
import NativeEuler
import OrbitFixed

noncomputable section
open NumberField Filter Finset MulAction
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped BigOperators Topology

namespace Nightfall.V21.Dedekind

/-- The actual fixed field of an open stabilizer is a number field. -/
theorem actual_open_subgroup_field (H : Subgroup GalQ)
    (ho : IsOpen (H : Set GalQ)) :
    NumberField (IntermediateField.fixedField H) := by
  have hfix := InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup GalQ)
  have hf : FiniteDimensional ℚ (IntermediateField.fixedField H) := by
    apply (InfiniteGalois.isOpen_iff_finite _).mp
    rw [hfix]
    exact ho
  exact ⟨⟩

theorem actual_open_subgroup_fixing (H : Subgroup GalQ)
    (ho : IsOpen (H : Set GalQ)) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup GalQ)

/-- GLN's native unramified Frobenius formula supplies the actual ordinary
    log coefficient at every good rational prime, no character assumption. -/
theorem native_logCoeff_frobenius (F : IntermediateField ℚ Qbar) [NumberField F]
    {p : ℕ} (hp : p.Prime) (hu : inertia p ≤ F.fixingSubgroup)
    {σ : GalQ} (hσ : IsFrobenius p σ) :
    nativeDedekindLogCoeff F p =
      (MulAction.fixedBy (GalQ ⧸ F.fixingSubgroup) σ).ncard := by
  have h := mangoldt_field F hp (j := 1) (by omega) hu hσ
  simp only [pow_one] at h
  rw [mangoldt, LSeries.logMul, ← Complex.natCast_log] at h
  have hl : (Real.log (p:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have e := mul_left_cancel₀ hl h
  exact congrArg Complex.re e |>.trans (by simp)

theorem native_orbit_logCoeff (X : Type) [MulAction GalQ X] [Finite X]
    (ho : ∀ x : X, IsOpen (stabilizer GalQ x : Set GalQ))
    [Fintype (orbitRel.Quotient GalQ X)]
    [∀ o : orbitRel.Quotient GalQ X, Finite (GalQ ⧸ stabilizer GalQ o.out)]
    {p : ℕ} (hp : p.Prime)
    (hu : ∀ x : X, inertia p ≤ stabilizer GalQ x)
    {σ : GalQ} (hσ : IsFrobenius p σ) :
    (∑ o : orbitRel.Quotient GalQ X,
      @nativeDedekindLogCoeff (IntermediateField.fixedField (stabilizer GalQ o.out))
        _ (actual_open_subgroup_field _ (ho o.out)) p) = fixedCount X σ := by
  rw [orbit_fixedCount_sum GalQ X σ]
  push_cast
  apply sum_congr rfl
  intro o _
  let F := IntermediateField.fixedField (stabilizer GalQ o.out)
  letI : NumberField F := actual_open_subgroup_field _ (ho o.out)
  have hfix : F.fixingSubgroup = stabilizer GalQ o.out :=
    actual_open_subgroup_fixing _ (ho o.out)
  have hu' : inertia p ≤ F.fixingSubgroup := by rw [hfix]; exact hu o.out
  have he := native_logCoeff_frobenius F hp hu' hσ
  change nativeDedekindLogCoeff F p = _
  rw [he, hfix]
  simp [fixedCount, Set.ncard_def]

#print axioms actual_open_subgroup_field
#print axioms actual_open_subgroup_fixing
#print axioms native_logCoeff_frobenius
#print axioms native_orbit_logCoeff
end Nightfall.V21.Dedekind

```

## NativeSignal.lean

```lean
import NativeEuler
import FrobeniusMenu

noncomputable section
open Finset Filter NumberField Complex
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped BigOperators
namespace Nightfall.V21.Dedekind

/-- The signed prime coefficient of genuine number fields. -/
noncomputable def nativeSignedPrime {ι : Type} [Fintype ι]
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (p : Nat.Primes) : ℝ :=
  ∑ i, (a i:ℝ)*nativeDedekindLogCoeff (K i) p

theorem nativeSignedPrime_abs {ι : Type} [Fintype ι]
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (p : Nat.Primes) :
    |nativeSignedPrime K a p| ≤ ∑ i, |(a i:ℝ)| *(Module.finrank ℚ (K i):ℝ) := by
  unfold nativeSignedPrime
  calc
    _ ≤ ∑ i, |(a i:ℝ)*nativeDedekindLogCoeff (K i) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (nativeLogCoeff_abs_bound (K i) p) (abs_nonneg _)

theorem native_prime_term_summable (K : Type) [Field K] [NumberField K]
    (s : ℝ) (hs : 1 < s) :
    Summable (fun p : Nat.Primes => nativeDedekindLogCoeff K p/(p:ℕ)^s) := by
  have hsc : 1 < (s:ℂ).re := by simpa using hs
  have hsum : LSeriesSummable ((1:Hecke K).logCoeff) (s:ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re ((1:Hecke K).abscissa_lt hsc)
  have hr := (Complex.hasSum_re hsum.hasSum).summable
  have hreal : Summable (fun n : ℕ => nativeDedekindLogCoeff K n/(n:ℝ)^s) := by
    apply hr.congr
    intro n
    rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hsc),
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), Complex.div_ofReal_re]
    rfl
  exact hreal.comp_injective Subtype.val_injective

/-- A single finite exceptional prime set is enough. The actual ordinary
    Euler series and every higher-power error have already been discharged;
    only the degree-one coefficient identity needs to be supplied outside
    this finite set. -/
theorem native_finite_prime_menu {ι : Type} [Fintype ι]
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (ha : 0 < ∑ i,(a i:ℝ))
    (d : Nat.Primes → ℝ) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ p, |d p| ≤ D)
    (bad : Finset Nat.Primes)
    (hgood : ∀ p ∉ bad, nativeSignedPrime K a p = (d p)^2) (L : ℝ) :
    ∃ P : Finset Nat.Primes, L < ∑ p ∈ P, |d p| *Real.log (p:ℕ)/((p:ℝ)+1) := by
  classical
  let B : ℝ := ∑ i, |(a i:ℝ)| *(Module.finrank ℚ (K i):ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f (s : ℝ) (p : Nat.Primes) := nativeSignedPrime K a p/(p:ℕ)^s
  have hsum (s : ℝ) (hs : 1 < s) : Summable (f s) := by
    unfold f nativeSignedPrime
    simp_rw [Finset.sum_div]
    simp_rw [mul_div_assoc]
    generalize (Finset.univ : Finset ι) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((native_prime_term_summable (K i) s hs).mul_left (a i:ℝ)).add ih
  have hswap (s : ℝ) (hs : 1 < s) :
      (∑' p, f s p) =
        ∑ i, (a i:ℝ)*(∑' p : Nat.Primes, nativeDedekindLogCoeff (K i) p/(p:ℕ)^s) := by
    unfold f nativeSignedPrime
    simp_rw [Finset.sum_div, mul_div_assoc]
    rw [Summable.tsum_finsetSum]
    · simp [tsum_mul_left]
    · intro i _
      exact (native_prime_term_summable (K i) s hs).mul_left _
  have herror (s : ℝ) (hs : 1 < s) :
      |(∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) - ∑' p, f s p| ≤ B := by
    rw [hswap s hs, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ i, |(a i:ℝ)*(Real.log ‖dedekindZeta (K i) (s:ℂ)‖ -
        ∑' p : Nat.Primes, nativeDedekindLogCoeff (K i) p/(p:ℕ)^s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ B := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (nativeDedekind_prime_log_error (K i) s hs) (abs_nonneg _)
  let r (s : ℝ) (p : Nat.Primes) := if p ∈ bad then
    (nativeSignedPrime K a p - (d p)^2)/(p:ℕ)^s else 0
  have hr (s : ℝ) : HasSum (r s) (∑ p ∈ bad, r s p) :=
    hasSum_sum_of_ne_finset_zero (fun p hp => by simp [r,hp])
  have hrel (s : ℝ) (p : Nat.Primes) :
      (d p)^2/(p:ℕ)^s = f s p - r s p := by
    by_cases h : p ∈ bad
    · simp [r,h,f]; ring
    · simp [r,h,f,hgood p h]
  have hrem (s : ℝ) (hs : 1 < s) : |∑' p, r s p| ≤ bad.card*(B+D^2) := by
    rw [(hr s).tsum_eq]
    calc
      _ ≤ ∑ p ∈ bad, |r s p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ bad, (B+D^2) := by
        apply sum_le_sum
        intro p hp
        simp only [r,hp,ite_true,abs_div]
        have hp' : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.one_lt.le
        have hpow : (1:ℝ) ≤ ((p:ℕ):ℝ)^s := Real.one_le_rpow hp' (by linarith)
        rw [abs_of_nonneg (by positivity : 0 ≤ ((p:ℕ):ℝ)^s)]
        apply (div_le_self (abs_nonneg _) hpow).trans
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg (sq_nonneg (d p))]
        exact add_le_add (nativeSignedPrime_abs K a p) (by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd p) 2)
      _ = _ := by simp; ring
  have hexp (s : ℝ) (hs : 1 < s) :
      |(∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
        ∑' p : Nat.Primes, (d p)^2/(p:ℕ)^s| ≤ B+bad.card*(B+D^2) := by
    simp_rw [hrel]
    rw [(hsum s hs).tsum_sub (hr s).summable]
    have heq : (∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
          ((∑' p, f s p) - ∑' p, r s p) =
        ((∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
          ∑' p, f s p) + ∑' p, r s p := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (herror s hs) (hrem s hs))
  exact finite_prime_signal_of_actual_log K a ha (fun p : Nat.Primes => (p:ℕ))
    d D (B+bad.card*(B+D^2)) hD (fun p => by exact_mod_cast p.prop.two_le) hd hexp L

#print axioms nativeSignedPrime_abs
#print axioms native_prime_term_summable
#print axioms native_finite_prime_menu
end Nightfall.V21.Dedekind

```

## GeneralOrbitPole.lean

```lean
import Pullback
import Mathlib.Algebra.Group.Action.End

noncomputable section
open MulAction
namespace Nightfall.V21.Dedekind

/-- The signed orbit pole coefficient is positive for every group acting on
    two finite sets with distinct permutation characters. The acting group
    itself need not be finite. -/
theorem arbitrary_group_orbit_pole_positive {H X Y : Type}
    [Group H] [MulAction H X] [MulAction H Y] [Finite X] [Finite Y]
    (hdist : ∃ h : H, fixedCount X h ≠ fixedCount Y h) :
    0 < (orbitCount H (X×X):ℤ) + orbitCount H (Y×Y) -
      2*(orbitCount H (X×Y):ℤ) := by
  classical
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype Y := Fintype.ofFinite _
  let φ : H →* Equiv.Perm X × Equiv.Perm Y :=
    (MulAction.toPermHom H X).prod (MulAction.toPermHom H Y)
  let G := φ.range
  letI : Fintype G := Fintype.ofFinite _
  let π : H →* G := φ.rangeRestrict
  have hπ : Function.Surjective π := φ.rangeRestrict_surjective
  letI : MulAction G X := MulAction.compHom X ((MonoidHom.fst _ _).comp φ.range.subtype)
  letI : MulAction G Y := MulAction.compHom Y ((MonoidHom.snd _ _).comp φ.range.subtype)
  have hd : ∃ g : G, fixedCount X g ≠ fixedCount Y g := by
    obtain ⟨h,hh⟩ := hdist
    exact ⟨π h, hh⟩
  have hp := poleMultiplicity_pos hd
  unfold poleMultiplicity at hp
  have hxx := pullback_orbitCount (X := X×X) π hπ
  have hyy := pullback_orbitCount (X := Y×Y) π hπ
  have hxy := pullback_orbitCount (X := X×Y) π hπ
  change orbitCount H (X×X) = orbitCount G (X×X) at hxx
  change orbitCount H (Y×Y) = orbitCount G (Y×Y) at hyy
  change orbitCount H (X×Y) = orbitCount G (X×Y) at hxy
  rw [hxx,hyy,hxy]
  exact hp

#print axioms arbitrary_group_orbit_pole_positive
end Nightfall.V21.Dedekind

```

## NativeOrbitMenu.lean

```lean
import NativeOrbitField
import NativeSignal
import Pullback

noncomputable section
open NumberField Filter Finset MulAction
open GaussianFoundations GaussianFoundations.Motives
open scoped BigOperators Topology
namespace Nightfall.V21.Dedekind

variable {X Y : Type} [MulAction GalQ X] [MulAction GalQ Y] [Finite X] [Finite Y]

/-- The finite Galois set's orbit field is a genuine intermediate field. -/
def orbitField (Z : Type) [MulAction GalQ Z]
    (o : orbitRel.Quotient GalQ Z) : IntermediateField ℚ Qbar :=
  IntermediateField.fixedField (stabilizer GalQ o.out)

theorem orbitField_numberField (Z : Type) [MulAction GalQ Z]
    (ho : ∀ z : Z, IsOpen (stabilizer GalQ z : Set GalQ))
    (o : orbitRel.Quotient GalQ Z) : NumberField (orbitField Z o) :=
  actual_open_subgroup_field _ (ho o.out)

theorem orbitField_prime_sum (Z : Type) [MulAction GalQ Z] [Finite Z]
    (ho : ∀ z : Z, IsOpen (stabilizer GalQ z : Set GalQ))
    [Fintype (orbitRel.Quotient GalQ Z)]
    {p : ℕ} (hp : p.Prime)
    (hu : ∀ z : Z, inertia p ≤ stabilizer GalQ z)
    {σ : GalQ} (hσ : IsFrobenius p σ) :
    (∑ o : orbitRel.Quotient GalQ Z,
      @nativeDedekindLogCoeff (orbitField Z o) _
        (orbitField_numberField Z ho o) p) = fixedCount Z σ := by
  letI (o : orbitRel.Quotient GalQ Z) : Finite (GalQ ⧸ stabilizer GalQ o.out) :=
    Finite.of_equiv (orbit GalQ o.out) (orbitEquivQuotientStabilizer GalQ _)
  exact native_orbit_logCoeff Z ho hp hu hσ

theorem product_stabilizer_open {Z W : Type}
    [MulAction GalQ Z] [MulAction GalQ W]
    (hz : ∀ z : Z, IsOpen (stabilizer GalQ z : Set GalQ))
    (hw : ∀ w : W, IsOpen (stabilizer GalQ w : Set GalQ)) (x : Z × W) :
    IsOpen (stabilizer GalQ x : Set GalQ) := by
  have heq : (stabilizer GalQ x : Set GalQ) =
    (stabilizer GalQ x.1 : Set GalQ) ∩ (stabilizer GalQ x.2 : Set GalQ) := by
    ext g
    change g • x = x ↔ g • x.1 = x.1 ∧ g • x.2 = x.2
    exact Prod.ext_iff
  rw [heq]
  exact (hz x.1).inter (hw x.2)

theorem product_stabilizer_inertia {Z W : Type}
    [MulAction GalQ Z] [MulAction GalQ W] {p : ℕ}
    (hz : ∀ z : Z, inertia p ≤ stabilizer GalQ z)
    (hw : ∀ w : W, inertia p ≤ stabilizer GalQ w) (x : Z × W) :
    inertia p ≤ stabilizer GalQ x := by
  intro g hg
  exact Prod.ext (hz x.1 hg) (hw x.2 hg)

theorem arbitrary_fixedCount_prod {H Z W : Type} [Group H] [MulAction H Z]
    [MulAction H W] [Finite Z] [Finite W] (g : H) :
    fixedCount (Z×W) g = fixedCount Z g * fixedCount W g := by
  let e : fixedBy (Z×W) g ≃ (fixedBy Z g × fixedBy W g) := {
    toFun := fun p => ⟨⟨p.1.1, mem_fixedBy.mpr
      (congrArg Prod.fst (mem_fixedBy.mp p.2))⟩,
      ⟨p.1.2, mem_fixedBy.mpr (congrArg Prod.snd (mem_fixedBy.mp p.2))⟩⟩
    invFun := fun p => ⟨(p.1.1,p.2.1), mem_fixedBy.mpr
      (Prod.ext (mem_fixedBy.mp p.1.2) (mem_fixedBy.mp p.2.2))⟩
    left_inv := by intro p; ext <;> rfl
    right_inv := by intro p; ext <;> rfl }
  unfold fixedCount
  rw [Nat.card_congr e, Nat.card_prod]

set_option maxHeartbeats 2000000 in
/-- True arithmetic realization of the square of the difference of finite
    Galois permutation characters. All orbit fields are constructed by
    the formal Galois correspondence. No prime-density assumptions. -/
theorem actual_galois_orbit_menu
    (hx : ∀ x : X, IsOpen (stabilizer GalQ x : Set GalQ))
    (hy : ∀ y : Y, IsOpen (stabilizer GalQ y : Set GalQ))
    (hpos : 0 < (orbitCount GalQ (X×X):ℤ) + orbitCount GalQ (Y×Y) -
      2*(orbitCount GalQ (X×Y):ℤ))
    (Frob : Nat.Primes → GalQ)
    (hFrob : ∀ p : Nat.Primes, IsFrobenius p (Frob p))
    (bad : Finset Nat.Primes)
    (hgood : ∀ p ∉ bad,
      (∀ x : X, inertia p ≤ stabilizer GalQ x) ∧
      (∀ y : Y, inertia p ≤ stabilizer GalQ y))
    (L : ℝ) :
    ∃ P : Finset Nat.Primes, L < ∑ p ∈ P,
      |(fixedCount X (Frob p):ℝ) - fixedCount Y (Frob p)| *
      Real.log (p:ℕ)/((p:ℝ)+1) := by
  classical
  let A := orbitRel.Quotient GalQ (X×X)
  let B := orbitRel.Quotient GalQ (Y×Y)
  let C := orbitRel.Quotient GalQ (X×Y)
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype C := Fintype.ofFinite _
  let Kf : (A ⊕ B) ⊕ C → IntermediateField ℚ Qbar := fun i => match i with
    | .inl (.inl o) => orbitField (X×X) o
    | .inl (.inr o) => orbitField (Y×Y) o
    | .inr o => orbitField (X×Y) o
  let K : (A ⊕ B) ⊕ C → Type := fun i => Kf i
  letI hK (i : (A ⊕ B) ⊕ C) : Field (K i) := inferInstanceAs (Field (Kf i))
  letI hNF (i : (A ⊕ B) ⊕ C) : NumberField (K i) := by
    rcases i with (o|o)|o
    · exact orbitField_numberField _ (product_stabilizer_open hx hx) o
    · exact orbitField_numberField _ (product_stabilizer_open hy hy) o
    · exact orbitField_numberField _ (product_stabilizer_open hx hy) o
  let a : (A ⊕ B) ⊕ C → ℤ := fun i => if i.isRight then -2 else 1
  have ha : 0 < ∑ i, (a i:ℝ) := by
    simp [Fintype.sum_sum_type, a, ← Nat.card_eq_fintype_card]
    have hh : 0 < (orbitCount GalQ (X×X):ℝ) + orbitCount GalQ (Y×Y) - 2*orbitCount GalQ (X×Y) := by exact_mod_cast hpos
    change (Nat.card C:ℝ)*2 < (Nat.card A:ℝ)+(Nat.card B:ℝ)
    unfold orbitCount at hh
    linarith
  let d (p : Nat.Primes) : ℝ := (fixedCount X (Frob p):ℝ) - fixedCount Y (Frob p)
  let D : ℝ := (Nat.card X:ℝ)+(Nat.card Y:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd (p : Nat.Primes) : |d p| ≤ D := by
    dsimp [d,D]
    have hx' : fixedCount X (Frob p) ≤ Nat.card X :=
      Nat.card_le_card_of_injective (fun a : fixedBy X (Frob p) => (a:X)) Subtype.val_injective
    have hy' : fixedCount Y (Frob p) ≤ Nat.card Y :=
      Nat.card_le_card_of_injective (fun a : fixedBy Y (Frob p) => (a:Y)) Subtype.val_injective
    have hx'' : (fixedCount X (Frob p):ℝ) ≤ Nat.card X := by exact_mod_cast hx'
    have hy'' : (fixedCount Y (Frob p):ℝ) ≤ Nat.card Y := by exact_mod_cast hy'
    apply abs_le.mpr
    constructor <;> linarith [show 0 ≤ (fixedCount X (Frob p):ℝ) by positivity, show 0 ≤ (fixedCount Y (Frob p):ℝ) by positivity]
  have hgood' (p : Nat.Primes) (hp : p ∉ bad) : nativeSignedPrime K a p = (d p)^2 := by
    obtain ⟨ux,uy⟩ := hgood p hp
    have hxx := orbitField_prime_sum (X×X) (product_stabilizer_open hx hx)
      p.prop (product_stabilizer_inertia ux ux) (hFrob p)
    have hyy := orbitField_prime_sum (Y×Y) (product_stabilizer_open hy hy)
      p.prop (product_stabilizer_inertia uy uy) (hFrob p)
    have hxy := orbitField_prime_sum (X×Y) (product_stabilizer_open hx hy)
      p.prop (product_stabilizer_inertia ux uy) (hFrob p)
    unfold nativeSignedPrime
    simp only [Fintype.sum_sum_type]
    simp [a,K,Kf, ← Finset.mul_sum]
    rw [hxx,hyy,hxy]
    simp [d,arbitrary_fixedCount_prod]
    ring
  exact native_finite_prime_menu K a ha d D hD hd bad hgood' L

#print axioms orbitField_prime_sum
#print axioms product_stabilizer_open
#print axioms product_stabilizer_inertia
#print axioms actual_galois_orbit_menu
end Nightfall.V21.Dedekind

```

## DedekindPrimeMenu.lean

```lean
import NativeOrbitMenu
import GeneralOrbitPole

noncomputable section
open NumberField Filter Finset MulAction
open GaussianFoundations GaussianFoundations.Motives
open scoped BigOperators Topology
namespace Nightfall.V21.Dedekind

theorem quotient_stabilizer_conj (H : Subgroup GalQ) (g : GalQ) :
    (stabilizer GalQ (g : GalQ ⧸ H) : Set GalQ) =
      (fun h : GalQ => g⁻¹*h*g) ⁻¹' (H : Set GalQ) := by
  ext h
  change ((h*g : GalQ) : GalQ ⧸ H) = (g : GalQ ⧸ H) ↔ g⁻¹*h*g ∈ H
  rw [eq_comm, QuotientGroup.eq]
  rfl

theorem quotient_stabilizer_open (H : Subgroup GalQ) (ho : IsOpen (H:Set GalQ))
    (x : GalQ ⧸ H) : IsOpen (stabilizer GalQ x : Set GalQ) := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep x
  rw [quotient_stabilizer_conj]
  exact ho.preimage (by fun_prop)

theorem normal_le_quotient_stabilizer (N H : Subgroup GalQ) [N.Normal]
    (hNH : N ≤ H) (x : GalQ ⧸ H) : N ≤ stabilizer GalQ x := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep x
  intro h hh
  have he := quotient_stabilizer_conj H g
  change h ∈ (stabilizer GalQ (g : GalQ ⧸ H) : Set GalQ)
  rw [he]
  have hc := (inferInstance : N.Normal).conj_mem h hh g⁻¹
  exact hNH (by simpa using hc)

theorem trim_prime_menu (w : Nat.Primes → ℝ) (hw : ∀ p, 0 ≤ w p)
    (bad : Finset Nat.Primes) (L : ℝ)
    (h : ∃ P : Finset Nat.Primes, L + ∑ p ∈ bad, w p < ∑ p ∈ P, w p) :
    ∃ P : Finset Nat.Primes, Disjoint P bad ∧ L < ∑ p ∈ P, w p := by
  classical
  obtain ⟨P,hP⟩ := h
  refine ⟨P \ bad, Finset.disjoint_sdiff.symm, ?_⟩
  have e : (∑ p ∈ P \ bad, w p)+(∑ p ∈ P ∩ bad, w p) = ∑ p ∈ P, w p := by
    have hh : Disjoint (P \ bad) (P ∩ bad) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
    rw [← Finset.sum_union hh]
    congr 1
    ext p
    simp
    tauto
  have hi : (∑ p ∈ P ∩ bad, w p) ≤ ∑ p ∈ bad, w p :=
    sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => hw p)
  linarith

/-- Native arithmetic endpoint: two actual number fields in the algebraic
    closure whose Galois permutation characters differ have arbitrarily
    large weighted first-prime coefficient contrast, wholly at primes
    unramified in both fields. No prime distribution premise. -/
theorem native_dedekind_prime_contrast (F E : IntermediateField ℚ Qbar)
    [NumberField F] [NumberField E]
    (hdist : ∃ σ : GalQ,
      (fixedBy (GalQ ⧸ F.fixingSubgroup) σ).ncard ≠
      (fixedBy (GalQ ⧸ E.fixingSubgroup) σ).ncard)
    (L : ℝ) :
    ∃ P : Finset Nat.Primes,
      (∀ p ∈ P, inertia p ≤ F.fixingSubgroup ∧ inertia p ≤ E.fixingSubgroup) ∧
      L < ∑ p ∈ P, |nativeDedekindLogCoeff F p - nativeDedekindLogCoeff E p| *
        Real.log (p:ℕ)/((p:ℝ)+1) := by
  classical
  let X := GalQ ⧸ F.fixingSubgroup
  let Y := GalQ ⧸ E.fixingSubgroup
  letI : Finite X := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  letI : Finite Y := Subgroup.quotient_finite_of_isOpen _ E.fixingSubgroup_isOpen
  have hx (x : X) : IsOpen (stabilizer GalQ x : Set GalQ) :=
    quotient_stabilizer_open _ F.fixingSubgroup_isOpen x
  have hy (y : Y) : IsOpen (stabilizer GalQ y : Set GalQ) :=
    quotient_stabilizer_open _ E.fixingSubgroup_isOpen y
  have hdist' : ∃ σ : GalQ, fixedCount X σ ≠ fixedCount Y σ := by
    obtain ⟨σ,hσ⟩ := hdist
    exact ⟨σ, by simpa [X,Y,fixedCount,Set.ncard_def] using hσ⟩
  have hpos := arbitrary_group_orbit_pole_positive hdist' 
  have hf : ∀ᶠ p : Nat.Primes in cofinite, inertia p ≤ F.fixingSubgroup :=
    (eventually_primes_iff (Q := fun p => inertia p ≤ F.fixingSubgroup)).2
      (eventually_inertia_le F)
  have he : ∀ᶠ p : Nat.Primes in cofinite, inertia p ≤ E.fixingSubgroup :=
    (eventually_primes_iff (Q := fun p => inertia p ≤ E.fixingSubgroup)).2
      (eventually_inertia_le E)
  let bad := (Filter.eventually_cofinite.1 (hf.and he)).toFinset
  have hgood (p : Nat.Primes) (hp : p ∉ bad) :
      inertia p ≤ F.fixingSubgroup ∧ inertia p ≤ E.fixingSubgroup := by
    by_contra hh
    exact hp ((Set.Finite.mem_toFinset _).2 hh)
  have hgood' (p : Nat.Primes) (hp : p ∉ bad) :
      (∀ x : X, inertia p ≤ stabilizer GalQ x) ∧
      (∀ y : Y, inertia p ≤ stabilizer GalQ y) := by
    obtain ⟨hf,he⟩ := hgood p hp
    exact ⟨normal_le_quotient_stabilizer _ _ hf, normal_le_quotient_stabilizer _ _ he⟩
  choose Frob hFrob using fun p : Nat.Primes => exists_isFrobenius p.prop
  let w (p : Nat.Primes) : ℝ :=
    |(fixedCount X (Frob p):ℝ) - fixedCount Y (Frob p)| *
      Real.log (p:ℕ)/((p:ℝ)+1)
  have hw (p : Nat.Primes) : 0 ≤ w p := by
    have hp : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.one_lt.le
    exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hp)) (by positivity)
  obtain ⟨P,hP,hL⟩ := trim_prime_menu w hw bad L
    (actual_galois_orbit_menu hx hy hpos Frob hFrob bad hgood' (L + ∑ p ∈ bad,w p))
  refine ⟨P, fun p hp => hgood p (Finset.disjoint_left.mp hP hp), hL.trans_eq ?_⟩
  apply sum_congr rfl
  intro p hp
  obtain ⟨uF,uE⟩ := hgood p (Finset.disjoint_left.mp hP hp)
  unfold w
  rw [native_logCoeff_frobenius F p.prop uF (hFrob p),
    native_logCoeff_frobenius E p.prop uE (hFrob p)]
  simp [X,Y,fixedCount, Set.ncard_def]

#print axioms quotient_stabilizer_conj
#print axioms quotient_stabilizer_open
#print axioms normal_le_quotient_stabilizer
#print axioms trim_prime_menu
#print axioms native_dedekind_prime_contrast
end Nightfall.V21.Dedekind

```

## DedekindPowerContrast.lean

```lean
import DedekindPrimeMenu

noncomputable section
open NumberField Filter Finset MulAction
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Conductors
open GaussianFoundations.Statement GaussianFoundations.Statement.Hecke
open scoped BigOperators Topology
namespace Nightfall.V21.Dedekind

/-- The exact literal logarithmic coefficient at a good prime power is the
    Frobenius fixed-point count divided by its power exponent. -/
theorem native_logCoeff_frobenius_power
    (F : IntermediateField ℚ Qbar) [NumberField F]
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hu : inertia p ≤ F.fixingSubgroup)
    {σ : GalQ} (hσ : IsFrobenius p σ) :
    (j:ℝ)*nativeDedekindLogCoeff F (p^j) =
      (fixedBy (GalQ ⧸ F.fixingSubgroup) (σ^j)).ncard := by
  have h := mangoldt_field F hp hj hu hσ
  rw [mangoldt, LSeries.logMul, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow] at h
  have hl : (Real.log (p:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have h' : (Real.log (p:ℝ):ℂ) *
      ((j:ℂ)*((1:Hecke F).logCoeff (p^j))) =
        (Real.log (p:ℝ):ℂ) * ((fixedBy (GalQ ⧸ F.fixingSubgroup) (σ^j)).ncard : ℂ) := by
    push_cast at h
    rw [← Complex.natCast_log] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have e := congrArg Complex.re (mul_left_cancel₀ hl h')
  simpa [nativeDedekindLogCoeff, Complex.mul_re] using e

/-- One unequal genuine unramified prime-power log coefficient, even at a
    higher power, forces arbitrarily large first-prime contrast at
    genuine good primes. No Chebotarev or analytic zero hypothesis. -/
theorem native_dedekind_contrast_from_one_power
    (F E : IntermediateField ℚ Qbar) [NumberField F] [NumberField E]
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hF : inertia p ≤ F.fixingSubgroup)
    (hE : inertia p ≤ E.fixingSubgroup)
    (hneq : nativeDedekindLogCoeff F (p^j) ≠ nativeDedekindLogCoeff E (p^j))
    (L : ℝ) :
    ∃ P : Finset Nat.Primes,
      (∀ q ∈ P, inertia q ≤ F.fixingSubgroup ∧ inertia q ≤ E.fixingSubgroup) ∧
      L < ∑ q ∈ P, |nativeDedekindLogCoeff F q - nativeDedekindLogCoeff E q| *
        Real.log (q:ℕ)/((q:ℝ)+1) := by
  obtain ⟨σ,hσ⟩ := exists_isFrobenius hp
  have hf := native_logCoeff_frobenius_power F hp hj hF hσ
  have he := native_logCoeff_frobenius_power E hp hj hE hσ
  apply native_dedekind_prime_contrast F E _ L
  refine ⟨σ^j, ?_⟩
  intro heq
  apply hneq
  have hh : (j:ℝ)*nativeDedekindLogCoeff F (p^j) =
      (j:ℝ)*nativeDedekindLogCoeff E (p^j) := by rw [hf,he,heq]
  exact mul_left_cancel₀ (by exact_mod_cast hj.ne') hh

#print axioms native_logCoeff_frobenius_power
#print axioms native_dedekind_contrast_from_one_power
end Nightfall.V21.Dedekind

```

## NativePrimeAudit.lean

```lean
import DedekindPrimeMenu
open Nightfall.V21.Dedekind
#print axioms actual_open_subgroup_field
#print axioms actual_open_subgroup_fixing
#print axioms native_logCoeff_frobenius
#print axioms native_orbit_logCoeff
#print axioms nativeSignedPrime_abs
#print axioms native_prime_term_summable
#print axioms native_finite_prime_menu
#print axioms arbitrary_group_orbit_pole_positive
#print axioms orbitField_numberField
#print axioms orbitField_prime_sum
#print axioms product_stabilizer_open
#print axioms product_stabilizer_inertia
#print axioms arbitrary_fixedCount_prod
#print axioms actual_galois_orbit_menu
#print axioms quotient_stabilizer_conj
#print axioms quotient_stabilizer_open
#print axioms normal_le_quotient_stabilizer
#print axioms trim_prime_menu
#print axioms native_dedekind_prime_contrast

```

## Replay

Compile the preceding certificates, compile the original upstream GLN EulerFactors import cone (all source unchanged), then these six source modules in the displayed order, followed by NativePrimeAudit. Independently run leanchecker on each module.
