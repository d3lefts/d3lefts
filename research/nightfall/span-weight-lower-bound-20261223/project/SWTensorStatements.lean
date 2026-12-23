import SWOrderStatements

/-! # Saturation criterion and tensor products: frozen propositions -/

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

/-- For an intersecting code, the determination order equals the minimum distance for
every phase, or equivalently for the worst phase, exactly when `σ = d` and `h_D ≤ d`. -/
def claimCriterion : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Intersecting C →
    ((∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
        detOrder (phaseMemory C ζ) = minDist C) ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C)) ∧
    (worstOrder C = minDist C ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C))

/-- Tensor laws of the code invariants, for nonzero codes. -/
def claimTensorLaws : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), C₁ ≠ ⊥ → C₂ ≠ ⊥ →
      spanWeight (tensorCode C₁ C₂) = spanWeight C₁ * spanWeight C₂ ∧
      dualOrder (tensorCode C₁ C₂) = max (dualOrder C₁) (dualOrder C₂) ∧
      (Intersecting C₁ → Intersecting C₂ → Intersecting (tensorCode C₁ C₂))

/-- Determination orders of product codes with intersecting factors. -/
def claimTensorPhases : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), C₁ ≠ ⊥ → C₂ ≠ ⊥ → Intersecting C₁ → Intersecting C₂ →
      worstOrder (tensorCode C₁ C₂) =
        max (max (dualOrder C₁) (dualOrder C₂)) (spanWeight C₁ * spanWeight C₂) ∧
      cliffordOrder (tensorCode C₁ C₂) =
        max (max (dualOrder C₁) (dualOrder C₂)) (spanWeight C₁ * spanWeight C₂) ∧
      (max (dualOrder C₁) (dualOrder C₂) ≤ spanWeight C₁ * spanWeight C₂ →
        ∀ ζ : Word (ι × κ) → ℂ, (∀ c ∈ tensorCode C₁ C₂, ‖ζ c‖ = 1) →
          detOrder (phaseMemory (tensorCode C₁ C₂) ζ) = spanWeight C₁ * spanWeight C₂)

end Nightfall.SpanWeight
