import Nightfall.RCPP.LinearPowers
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Definitions for the Real Conditions certificates

A code is an injective linear map `Φ : K^σ → K^ι`; a possibility space is a subspace `W` of the
message space. The certificate ideal `J_r(W)` is `obstruction` of the published Calculus of
Structure package, applied to the coordinate forms of `Φ`. -/

open scoped TensorProduct
open MvPolynomial Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Code

variable {K : Type} [Field K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [DecidableEq ι]

/-- The linear form of a functional `lam`, as a polynomial. -/
noncomputable def linForm (lam : (σ → K) →ₗ[K] K) : MvPolynomial σ K :=
  ∑ k, C (lam (Pi.single k 1)) * X k

/-- The coordinate form `ℓ_i` of the code. -/
noncomputable def coordForm (Φ : (σ → K) →ₗ[K] (ι → K)) (i : ι) : MvPolynomial σ K :=
  linForm ((LinearMap.proj i).comp Φ)

/-- `I(W)`. -/
noncomputable def idealOf (W : Submodule K (σ → K)) : Ideal (MvPolynomial σ K) :=
  Nightfall.Recoverability.vanishingIdeal (W : Set (σ → K))

/-- `J_r(W) = Φ^* I(Z_r)`. -/
noncomputable def certIdeal [DecidableEq K] (Φ : (σ → K) →ₗ[K] (ι → K))
    (W : Submodule K (σ → K)) (r : ℕ) : Ideal (MvPolynomial σ K) :=
  obstruction (coordForm Φ) (W : Set (σ → K)) r

/-- The coordinate subspace `K^S`. -/
def siteSpace (K : Type) [Field K] {ι : Type} (S : Finset ι) : Submodule K (ι → K) where
  carrier := {z | ∀ i, i ∉ S → z i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    rw [Pi.smul_apply, ha i hi, smul_zero]

/-- The edit arrangement `Z_r = ⋃_{|S| ≤ r-1} (U + K^S)`; it is empty for `r = 0`. -/
def editSet (U : Submodule K (ι → K)) (r : ℕ) : Set (ι → K) :=
  ⋃ S : {S : Finset ι // S.card < r}, ((U ⊔ siteSpace K S.1 : Submodule K (ι → K)) : Set (ι → K))

/-- Hamming weight. -/
noncomputable def weight (z : ι → K) : ℕ := by
  classical exact (Finset.univ.filter fun i => z i ≠ 0).card

/-- The relative distance `d_rel(W) = min {wt Φ(x) : x ∉ W}` of a proper subspace. -/
noncomputable def dRel (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) : ℕ :=
  sInf {w | ∃ x, x ∉ W ∧ weight (Φ x) = w}

/-- The certificate threshold `τ(W) = max {r : J_s(W) = I(W)^s for all s ≤ r}` of a proper
subspace. -/
noncomputable def tau [DecidableEq K] (Φ : (σ → K) →ₗ[K] (ι → K))
    (W : Submodule K (σ → K)) : ℕ :=
  sSup {r | ∀ s ≤ r, certIdeal Φ W s = idealOf W ^ s}

end Code

section Tensor

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- The power `x^{⊗r}`. -/
noncomputable def tpow (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (r : ℕ)
    (x : V) : ⨂[K] _ : Fin r, V :=
  PiTensorProduct.tprod K fun _ => x

/-- `Sym^r(L)` for a subspace `L` of `V`: the tensors in the image of `L^{⊗r}` fixed by every
permutation of the factors. -/
noncomputable def symPow (r : ℕ) (L : Submodule K V) : Submodule K (⨂[K] _ : Fin r, V) where
  carrier := {t | t ∈ LinearMap.range (PiTensorProduct.map (R := K) fun _ : Fin r => L.subtype) ∧
    ∀ e : Equiv.Perm (Fin r), PiTensorProduct.reindex K (fun _ => V) e t = t}
  zero_mem' := ⟨Submodule.zero_mem _, fun e => map_zero _⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨Submodule.add_mem _ ha.1 hb.1, fun e => by rw [map_add, ha.2 e, hb.2 e]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨Submodule.smul_mem _ c ha.1, fun e => by rw [map_smul, ha.2 e]⟩

/-- The span of the powers `x^{⊗r}`, `x ∈ Y`: the `r`-th moments of signed laws on `Y`. -/
noncomputable def moments (r : ℕ) (Y : Set V) : Submodule K (⨂[K] _ : Fin r, V) :=
  Submodule.span K (tpow K r '' Y)

/-- Local span `L_S` of the site vectors `v`. -/
def localSpan {ι : Type} (v : ι → V) (S : Finset ι) : Submodule K V :=
  Submodule.span K (v '' (S : Set ι))

/-- `Z'_r = ⋃_{|S| ≤ r-1} L_S`. -/
def localSet (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type}
    (v : ι → V) (r : ℕ) : Set V :=
  ⋃ S : {S : Finset ι // S.card < r}, ((localSpan (K := K) v S.1 : Submodule K V) : Set V)

/-- The defect space `O_r = Sym^r(D) ∩ ∑_{|S| ≤ r-1} Sym^r(L_S)`. -/
noncomputable def defect {ι : Type} (v : ι → V) (D : Submodule K V) (r : ℕ) :
    Submodule K (⨂[K] _ : Fin r, V) :=
  symPow r D ⊓ ⨆ S : {S : Finset ι // S.card < r}, symPow r (localSpan (K := K) v S.1)

end Tensor

section Quotient

variable {K : Type} [Field K] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
  [DecidableEq ι]

/-- `U = Φ(W)`. -/
abbrev wordSpace (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) :
    Submodule K (ι → K) := W.map Φ

/-- The quotient `Q = K^ι / U`. -/
abbrev QuotSpace (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) : Type :=
  (ι → K) ⧸ wordSpace Φ W

/-- Site vectors `v_i = e_i mod U`. -/
noncomputable def siteVec (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (i : ι) :
    QuotSpace Φ W :=
  (wordSpace Φ W).mkQ (Pi.single i 1)

/-- The reduced encoding `x ↦ Φ(x) mod U`. -/
noncomputable def redMap (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) :
    (σ → K) →ₗ[K] QuotSpace Φ W :=
  (wordSpace Φ W).mkQ.comp Φ

/-- The codeword quotient `D = C / U`. -/
noncomputable def codeQuot (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) :
    Submodule K (QuotSpace Φ W) :=
  LinearMap.range (redMap Φ W)

/-- `O_r` of a code and a possibility space. -/
noncomputable def codeDefect (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (r : ℕ) :
    Submodule K (⨂[K] _ : Fin r, QuotSpace Φ W) :=
  defect (siteVec Φ W) (codeQuot Φ W) r

end Quotient

end Nightfall.RealCond
