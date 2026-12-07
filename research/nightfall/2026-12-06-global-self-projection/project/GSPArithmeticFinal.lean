import GSPArithmeticFrozen
import GSPArithmeticCoordinates

namespace Nightfall.GSP.Arithmetic
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Manuscript
noncomputable section

/-- The printed per-tick bound uses the minimal weak label dimensions
and the same local realization that preserves all record histories. -/
theorem reduced_budget_81 : ReducedBudget81 := by
  intro K I A _ _ _ _ X _ _ _ C M off
  obtain ⟨R, hR, htrace, _⟩ := weak_edge_36 C M off
  let p := fun i => Module.finrank K (localRows C M i)
  let Q : (i : I) → WeakLabel C M i ≃ₗ[K] (Fin (p i) → K) :=
    fun i => (Module.finBasis K (localRows C M i)).dualBasis.equivFun
  exact ⟨R, Q, hR, htrace, fun a => weak_update_arithmetic C M off R p Q a⟩

end
end Nightfall.GSP.Arithmetic
