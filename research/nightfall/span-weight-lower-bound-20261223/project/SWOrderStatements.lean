import SWStatements

/-! # The worst-phase order: definitions and frozen propositions

The upper bound that complements `SWStatements`. One hypothesis, `Reached`, covers both
intersecting codes and distance-saturated codes. Every `claim...` is a proposition. -/

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g` meets every nonzero codeword. Equivalently, its support is an information set. -/
def Meets (C : Code ι) (g : Word ι) : Prop :=
  ∀ c ∈ C, c ≠ 0 → ∃ i, g i ≠ 0 ∧ c i ≠ 0

/-- Any two nonzero codewords have a common site in their supports. -/
def Intersecting (C : Code ι) : Prop :=
  ∀ g ∈ C, g ≠ 0 → Meets C g

/-- The codewords of weight at most `σ(C)` that meet every nonzero codeword span `C`. -/
def Reached (C : Code ι) : Prop :=
  Submodule.span (ZMod 2) {g | g ∈ C ∧ wt g ≤ spanWeight C ∧ Meets C g} = C

end Defs

/-- Every phase has order between `σ` and `max(h_D, σ)`, and the worst phase, Clifford or
not, attains the maximum. -/
def claimWorstPhase : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    worstOrder C = max (dualOrder C) (spanWeight C) ∧
    cliffordOrder C = max (dualOrder C) (spanWeight C) ∧
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      UDA (max (dualOrder C) (spanWeight C)) (phaseMemory C ζ) ∧
      spanWeight C ≤ detOrder (phaseMemory C ζ)

/-- When `h_D ≤ σ`, every phase has order exactly `σ`. -/
def claimEveryPhase : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    dualOrder C ≤ spanWeight C → ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      detOrder (phaseMemory C ζ) = spanWeight C

/-- The correspondence for intersecting codes. -/
def claimIntersecting : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Intersecting C →
    worstOrder C = max (dualOrder C) (spanWeight C) ∧
    (dualOrder C ≤ spanWeight C → ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      detOrder (phaseMemory C ζ) = spanWeight C)

/-- Both classes satisfy the common hypothesis. -/
def claimReached : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι),
    (Intersecting C → Reached C) ∧ (DistanceSaturated C → Reached C)

end Nightfall.SpanWeight
