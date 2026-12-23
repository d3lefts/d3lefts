import DSDetermination
import DSDual

namespace Nightfall.DistanceSaturation

theorem tensorDistance : claimTensorDistance := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2
  exact minDist_tensor h1 h2

theorem tensorMinWords : claimTensorMinWords := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2 w
  exact isMinWord_tensor_iff h1 h2 w

theorem tensorDualOrder : claimTensorDualOrder := by
  intro ι κ _ _ _ _ C₁ C₂
  exact dualOrder_tensor C₁ C₂

/-- **Theorem DS(c).** -/
theorem dsC : claimDSc := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2
  exact ⟨saturated_tensor h1 h2, minDist_tensor h1.nontrivial h2.nontrivial,
    dualOrder_tensor C₁ C₂⟩

end Nightfall.DistanceSaturation
