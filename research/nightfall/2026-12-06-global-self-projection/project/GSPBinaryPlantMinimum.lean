import GSPBinaryPlantStatements
import GSPRevisedCodingEndpoints
import GSPManuscriptEndpointsB

namespace Nightfall.GSP.RevisedCoding
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.Manuscript Nightfall.GSP.Predictive
open Nightfall.GSP.Information Nightfall.GSP.AffineInformation
noncomputable section

variable {K I A : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]

/-- The pointwise alphabet bound and its simultaneous attainment give
exactly the sum of rounded binary widths in the revised Theorem 3.1. -/
theorem binary_plant_minimum_31 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (off : A → Plant X) :
    BinaryPlantMinimum31 C M off := by
  classical
  let Z := fun i => leastRows C M i →ₗ[K] K
  letI : ∀ i, Fintype (Z i) := fun i =>
    finiteDualAlphabet (K := K) (Y := ↥(leastRows C M i))
  have hc (i : I) : Fintype.card (Z i) = Fintype.card K ^ Module.finrank K (leastRows C M i) := by
    have hh := dual_card (K := K) (Y := ↥(leastRows C M i))
    rw [Nat.card_eq_fintype_card] at hh
    exact hh
  have hwidth (i : I) (n : ℕ) : Fintype.card (Z i) ≤ 2 ^ n ↔ binaryPlantCost C M i ≤ n := by
    have hsign : (∃ e : Z i → Fin n → Bool, Function.Injective e) ↔
        Fintype.card (Z i) ≤ 2 ^ n := by
      simpa only [Fintype.card_bool, Fintype.card_fin] using
        (Nightfall.GSP.Scalar.signature_count (Node := Z i) (Alphabet := Bool) (Mode := Fin n))
    exact hsign.symm.trans (binary_field_width (Z i) (Fintype.card K)
      (Module.finrank K (leastRows C M i)) n (field_card_gt_one (K := K)) (hc i))
  have h (b : I → ℕ) : BinaryPlantWidths C M off b ↔ ∀ i, binaryPlantCost C M i ≤ b i := by
    constructor
    · rintro ⟨V, inst, e, he, heq⟩ i
      letI := inst
      apply (hwidth i (b i)).mp
      rw [hc i]
      exact (strong_alphabet_lower C M off e he i).trans (heq i)
    · intro hb
      exact ⟨Z, inferInstance, fun i => rowEvalMap (leastRows C M i),
        strong_linear_attainment C M off, fun i => (hwidth i (b i)).mpr (hb i)⟩
  refine ⟨h, ?_⟩
  constructor
  · exact ⟨binaryPlantCost C M, (h _).mpr (fun _ => le_rfl), rfl⟩
  · rintro n ⟨b, hb, rfl⟩
    exact Finset.sum_le_sum (fun i _ => (h b).mp hb i)

end
end Nightfall.GSP.RevisedCoding
