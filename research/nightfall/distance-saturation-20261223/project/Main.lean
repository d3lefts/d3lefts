import DSOrder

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

theorem uniformLower : claimUniformLower := by
  intro ι _ _ C hC
  exact uniform_lower C hC

/-- **Theorem DS(b).** -/
theorem dsB : claimDSb := by
  intro ι _ _ C hC
  exact ⟨cliffordOrder_eq hC, worstOrder_eq hC, fun ζ hζ => uda_saturated hC ζ hζ⟩

theorem tensorOrder : claimTensorOrder := by
  intro ι κ _ _ _ _ C₁ C₂ h1 h2 hle
  have hs := saturated_tensor h1 h2
  have hd := minDist_tensor h1.nontrivial h2.nontrivial
  have hm : max (dualOrder (tensorCode C₁ C₂)) (minDist (tensorCode C₁ C₂)) =
      minDist C₁ * minDist C₂ := by
    rw [hd]
    exact max_eq_right ((dualOrder_tensor C₁ C₂).trans hle)
  exact ⟨(worstOrder_eq hs).trans hm, (cliffordOrder_eq hs).trans hm⟩

end Nightfall.DistanceSaturation
