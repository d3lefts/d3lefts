import GSPRevisedCodingStatements
import GSPManuscriptStatementsB

namespace Nightfall.GSP.RevisedCoding
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Manuscript
noncomputable section

variable {K I A : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]

/-- Each local alphabet is packed separately into its own binary register. -/
def BinaryPlantWidths (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X) (b : I → ℕ) : Prop :=
  ∃ (Z : I → Type) (inst : ∀ i, Fintype (Z i)) (e : (i : I) → X i → Z i),
    Encodes C M off e ∧ ∀ i, @Fintype.card (Z i) (inst i) ≤ 2 ^ b i

def binaryPlantCost (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (i : I) : ℕ :=
  ⌈(Module.finrank K (leastRows C M i) : ℝ) * Real.logb 2 (Fintype.card K : ℝ)⌉₊

def BinaryPlantMinimum31 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X) : Prop :=
  (∀ b, BinaryPlantWidths C M off b ↔ ∀ i, binaryPlantCost C M i ≤ b i) ∧
  IsLeast {n : ℕ | ∃ b, BinaryPlantWidths C M off b ∧ n = ∑ i, b i}
    (∑ i, binaryPlantCost C M i)


end
end Nightfall.GSP.RevisedCoding
