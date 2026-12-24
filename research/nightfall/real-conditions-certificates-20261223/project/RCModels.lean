import RCDefs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Further definitions used in the statements

Common moments, realization by laws, the two example families, extension of scalars and morphisms
of configurations. -/

open scoped TensorProduct
open MvPolynomial Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Restriction

variable {K : Type} [Field K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [DecidableEq ι]

/-- The intersection of the restricted ideals over the edit supports. -/
noncomputable def restrictedInter (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K))
    (r : ℕ) : Ideal (MvPolynomial σ K) :=
  ⨅ S : {S : Finset ι // S.card < r},
    Ideal.map (aeval (coordForm Φ)) (idealOf (wordSpace Φ W ⊔ siteSpace K S.1))

/-- The common `r`-th moments of signed laws on `D` and on `Z'_r`. -/
noncomputable def commonMoments (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ) :
    Submodule K (⨂[K] _ : Fin r, QuotSpace Φ W) :=
  moments r (codeQuot Φ W : Set (QuotSpace Φ W)) ⊓ moments r (localSet K (siteVec Φ W) r)

end Restriction

section Laws

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- `P / J ≅ O` by the identity on representatives, for subspaces `J, P, O` of one space. -/
def QuotientIs (P J O : Submodule K V) : Prop :=
  ∃ e : (↥P ⧸ J.submoduleOf P) ≃ₗ[K] O, ∀ t : P, (e (Submodule.Quotient.mk t) : V) = t

end Laws

section RealLaws

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- `K_φ(Y)`: nonnegative combinations of the powers `y^{⊗r}`, `y ∈ Y`. -/
def posMoments (r : ℕ) (Y : Set V) : Set (⨂[ℝ] _ : Fin r, V) :=
  {t | ∃ (κ : Type) (_ : Fintype κ) (b : κ → ℝ) (z : κ → V), (∀ l, 0 ≤ b l) ∧ (∀ l, z l ∈ Y) ∧
    t = ∑ l, b l • tpow ℝ r (z l)}

/-- `t` is the `r`-th moment of a finitely supported probability law on `Y`. -/
def IsLawMoment (r : ℕ) (Y : Set V) (t : ⨂[ℝ] _ : Fin r, V) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → ℝ) (y : κ → V), (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
    (∀ l, y l ∈ Y) ∧ t = ∑ l, p l • tpow ℝ r (y l)

end RealLaws

section FourTwoTwo

variable (K : Type) [Field K]

/-- The [4,3,2] even-weight code with generators 1111, 1100, 0110. -/
def evenCode : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun a := ![a 0 + a 1, a 0 + a 1 + a 2, a 0 + a 2, a 0]
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c a := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The message subspace encoding the span of 1111. -/
def evenSpace : Submodule K (Fin 3 → K) where
  carrier := {a | a 1 = 0 ∧ a 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Pi.add_apply, h1, h3, add_zero], by rw [Pi.add_apply, h2, h4, add_zero]⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by rw [Pi.smul_apply, h1, smul_zero], by rw [Pi.smul_apply, h2, smul_zero]⟩

end FourTwoTwo

section Gap

variable {K : Type} [Field K] {q : ℕ}

/-- The pairs `i < j`. -/
abbrev Pairs (q : ℕ) : Type := {p : Fin q × Fin q // p.1 < p.2}

/-- Site vectors: all `e_i` and all `e_i + e_j`. -/
def gapVec (K : Type) [Field K] (q : ℕ) : Fin q ⊕ Pairs q → (Fin q → K) :=
  Sum.elim (fun i => Pi.single i 1) fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1

/-- The code realizing the configuration `(gapVec, K δ)`. -/
def gapCode (δ : Fin q → K) : (Option (Pairs q) → K) →ₗ[K] (Fin q ⊕ Pairs q → K) where
  toFun a := Sum.elim (fun i => a none * δ i - ∑ p : Pairs q, a (some p) * gapVec K q (Sum.inr p) i)
    fun p => a (some p)
  map_add' a b := by
    funext s
    cases s with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    | inr p => rfl
  map_smul' c a := by
    funext s
    cases s with
    | inl i =>
      simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
        Finset.mul_sum, mul_assoc]
    | inr p => rfl

/-- The messages with vanishing first coordinate. -/
def gapSpace (K : Type) [Field K] (q : ℕ) : Submodule K (Option (Pairs q) → K) :=
  LinearMap.ker (LinearMap.proj none)

/-- `δ` lies outside every span of fewer than `q` sites. -/
def Generic (δ : Fin q → K) : Prop :=
  ∀ S : Finset (Fin q ⊕ Pairs q), S.card < q → δ ∉ Submodule.span K (gapVec K q '' (S : Set _))

end Gap

section Extension

variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- A vector over `F`, read over `K`. -/
def baseVec (F K : Type) [Field F] [Field K] [Algebra F K] {τ : Type} (x : τ → F) : τ → K :=
  fun k => algebraMap F K (x k)

/-- `Φ ⊗ K`: the same generator matrix over `K`. -/
def extCode (K : Type) [Field K] [Algebra F K] (Φ : (σ → F) →ₗ[F] (ι → F)) :
    (σ → K) →ₗ[K] (ι → K) where
  toFun a i := ∑ k, a k * algebraMap F K (Φ (Pi.single k 1) i)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- `W ⊗ K`. -/
def extSpace (K : Type) [Field K] [Algebra F K] (W : Submodule F (σ → F)) :
    Submodule K (σ → K) :=
  Submodule.span K (baseVec F K '' (W : Set (σ → F)))

end Extension

section Morphism

variable {K : Type} [Field K] {σ ι σ' ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [DecidableEq ι] [Fintype σ'] [DecidableEq σ'] [Fintype ι'] [DecidableEq ι']

/-- `T^{⊗r}`; on symmetric tensors this is `Sym^r(T)`. -/
noncomputable def powMap {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (r : ℕ) (T : V →ₗ[K] V') : (⨂[K] _ : Fin r, V) →ₗ[K] ⨂[K] _ : Fin r, V' :=
  PiTensorProduct.map fun _ => T

/-- A morphism of quotient configurations: a linear map sending every site vector to a multiple
of a site vector and `D` into `D'`, injective on `D`. -/
structure ConfigMorphism (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K))
    (Φ' : (σ' → K) →ₗ[K] (ι' → K)) (W' : Submodule K (σ' → K)) where
  toMap : QuotSpace Φ W →ₗ[K] QuotSpace Φ' W'
  site : ι → ι'
  map_site : ∀ i, ∃ c : K, toMap (siteVec Φ W i) = c • siteVec Φ' W' (site i)
  map_code : ∀ y ∈ codeQuot Φ W, toMap y ∈ codeQuot Φ' W'
  injOn : ∀ y ∈ codeQuot Φ W, toMap y = 0 → y = 0

end Morphism

end Nightfall.RealCond
