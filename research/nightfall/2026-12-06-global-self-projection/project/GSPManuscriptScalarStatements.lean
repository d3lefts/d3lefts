import GSPScalarArchitecture
import GSPMinima

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Scalar

/-- Actual separate grouped coupling closure. Each component is supported
on its own group; individual grouped pullbacks must land in the
corresponding recipient subspace. -/
def GroupAdmissible {K J G A : Type} [Field K] [DecidableEq G]
    (C : Submodule K (J → K)) (M : A → (J → K) →ₗ[K] (J → K))
    (group : J → G) (V : G → Submodule K (J → K)) : Prop :=
  (∀ g, V g ≤ supportPart group g) ∧
  (∀ g v, v ∈ C → projection group g v ∈ V g) ∧
  (∀ a g h v, v ∈ V g → projection group h (M a v) ∈ V h)

/-- Theorem 4.2 in finite coordinate row representation: the enlarged
word-closure is the direct sum of the independently minimal grouped
strong closures, including the exact field-symbol memory count. -/
def ScalarArchitecture42 : Prop :=
  ∀ (K J G A B : Type) [Field K] [Fintype K] [Fintype J]
    [Fintype G] [DecidableEq G]
    (C : Submodule K (J → K)) (M : A → (J → K) →ₗ[K] (J → K))
    (group : J → G) (lam : B → G → K),
    (∀ g h,g ≠ h → ∃ b,lam b g ≠ lam b h) →
    let W := scalarSpace C M group lam
    let V := groupedPart group W
    W = groupedSpace C M group ∧
    IsLeast {V' | GroupAdmissible C M group V'} V ∧
    Module.finrank K W = ∑ g,Module.finrank K (V g) ∧
    Nat.card (W →ₗ[K] K) = Fintype.card K ^ (∑ g,Module.finrank K (V g))

/-- Universal guarantee across arbitrary finite coordinate ownership
assignments and reversible original row operators. Necessity already
holds in this restricted class; sufficiency holds without reversibility. -/
def UniversalScalarActivation {K Node Mode : Type} [Field K] [Fintype Node]
    [DecidableEq Node] (lam : Mode → Node → K) : Prop :=
  ∀ (J A : Type) [Fintype J] (owner : J → Node)
    (C : Submodule K (J → K)) (M : A → (J → K) →ₗ[K] (J → K)),
    (∀ a, Function.Bijective (M a)) →
    scalarSpace C M owner lam = groupedSpace C M owner

/-- Corollary 4.3: exact alphabet thresholds. The natural-power
conditions are the exact integer form of the manuscript's ceiling
logarithms, including the binary reversible obstruction. -/
def UniversalScalar43 : Prop :=
  ∀ (K Node Mode : Type) [Field K] [Fintype K] [Fintype Node]
    [DecidableEq Node] [Fintype Mode],
    (∀ lam : Mode → Node → K,
      UniversalScalarActivation lam ↔ Function.Injective (fun i b => lam b i)) ∧
    ((∃ lam : Mode → Node → K, UniversalScalarActivation lam) ↔
      Fintype.card Node ≤ Fintype.card K ^ Fintype.card Mode) ∧
    ((∃ lam : Mode → Node → K, (∀ b i, lam b i ≠ 0) ∧ UniversalScalarActivation lam) ↔
      Fintype.card Node ≤ (Fintype.card K-1) ^ Fintype.card Mode) ∧
    (Fintype.card K = 2 → 2 ≤ Fintype.card Node →
      ¬ ∃ lam : Mode → Node → K, (∀ b i, lam b i ≠ 0) ∧ UniversalScalarActivation lam) ∧
    (∀ (lam : Mode → Node → K), (∀ b i, lam b i ≠ 0) →
      ∀ (J : Type) (owner : J → Node) b, Function.Bijective (diagonal owner lam b))

end Nightfall.GSP.Manuscript
