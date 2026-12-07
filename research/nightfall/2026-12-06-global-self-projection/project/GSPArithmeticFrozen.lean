import GSPArithmeticBudget

namespace Nightfall.GSP.Arithmetic
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Manuscript

noncomputable section

def ReducedBudget81 : Prop :=
  ∀ {K I A : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (off : A → Plant X),
    let p := fun i => Module.finrank K (localRows C M i)
    let D := (i : I) × Fin (p i)
    ∃ (R : (i : I) → WeakLabel C M i →ₗ[K] X i)
      (Q : (i : I) → WeakLabel C M i ≃ₗ[K] (Fin (p i) → K)),
      (∀ i z, rowEvalMap (localRows C M i) (R i z) = z) ∧
      (∀ w x, weakOut (record C) (fun i z => R i z)
        (run (weakAffine C M off R) w (fun i => rowEvalMap (localRows C M i) (x i))) =
        record C (run (networkStep M off) w x)) ∧
      ∀ a : A, ∃ c : D → Circuit K D,
        (∀ (z : Plant (WeakLabel C M)) (s : D),
          eval (fun j => Q j.1 (z j.1) j.2) (c s) =
            Q s.1 (weakAffine C M off R a z s.1) s.2) ∧
        (∑ s, operationCount (c s)) ≤
          2 * ((∑ i, ∑ j, p i * p j) + ∑ i, p i)

end
end Nightfall.GSP.Arithmetic
