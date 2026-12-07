import GSPRevisedCodingStatements
import GSPTensorMarginal
import GSPStaticCode

namespace Nightfall.GSP.RevisedBridge
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Information
open Nightfall.GSP.AffineInformation Nightfall.GSP.RevisedCoding Nightfall.GEv6
open scoped BigOperators
noncomputable section

def Frozen_predictive_prefix_rate : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    {A : Type} (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)]
    (p : (i : I) → X i → ℝ), (∀ i x,0≤p i x) → (∀ i,∑ x,p i x=1) →
    let q := fun i => sliceMass (rowEvalMap (localRows C M i)) (p i)
    let qY := sliceMass (rowEvalMap (predictRows C M)) (prodMass p)
    Filter.Tendsto (fun m : ℕ =>
      ((∑ i, optimalLength (blockMass (q i) m)) - optimalLength (blockMass qY m)) / (m : ℝ))
      Filter.atTop (nhds (conditionalWyner (rowEvalMap (predictRows C M)) (prodMass p) / Real.log 2))

open Nightfall.GSP.TensorMarginal in
def codeWords (n : ℕ) : Finset (Site n → F) := by
  classical
  exact Finset.univ.filter (InCode n)

def codeCount (n : ℕ) : ℕ := (codeWords n).card

open Nightfall.GSP.TensorMarginal in
def amplitude (n : ℕ) (x : Site n → F) : ℝ := by
  classical
  exact if InCode n x then (Real.sqrt (codeCount n : ℝ))⁻¹ else 0

def codeProb (n : ℕ) : ℂ := ((codeCount n : ℝ)⁻¹ : ℝ)

open Nightfall.GSP.TensorMarginal in
def Frozen_normalized_tensor_marginal : Prop :=
  ∀ n : ℕ, 0 < codeCount n ∧
    (∑ x : Site n → F, amplitude n x ^ 2) = 1 ∧
    (∀ x y : Site n → F,
      ((amplitude n x * amplitude n y : ℝ) : ℂ) = coherent (codeProb n) x y) ∧
    ∀ (J : Finset (Site n)), J.card < 2^n → ∀ a a' : J → F,
      (∑ b : {i : Site n // i ∉ J} → F,
        coherent (codeProb n) (merge J a b) (merge J a' b)) =
      ∑ b : {i : Site n // i ∉ J} → F,
        dephased (codeProb n) (merge J a b) (merge J a' b)

open Nightfall.GSP.StaticCode in
def Frozen_seeded_static_transcripts : Prop :=
  ∀ {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (C : Submodule F (I → F)) [Fintype C] (d t : ℕ), DualDistance C d → t < d →
    ∀ (q : R → Fin t → (Fin t → F) → I)
      (trace : R → C → Fin t → F),
      (∀ r j a b,(∀ k : Fin t,k.val < j.val → a k = b k) → q r j a = q r j b) →
      (∀ r a,Function.Injective (fun j => q r j a)) →
      (∀ r x j,trace r x j = x.val (q r j (trace r x))) →
      ∀ (seedMass : R → ℝ), (∀ r,0 ≤ seedMass r) → (∑ r,seedMass r = 1) →
      ∀ a, (∑ r,seedMass r * sliceMass (trace r) (uniform C) a) =
        uniform (Fin t → F) a

end
end Nightfall.GSP.RevisedBridge
