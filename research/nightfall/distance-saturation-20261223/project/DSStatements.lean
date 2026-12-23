import GBCModel

/-! # Theorem DS, parts (a) and (c): definitions and frozen propositions

Source: `../THEOREM.md`. States, marginals and UDA are the definitions of the
Geometry Before Coherence model (`GBCFiniteCore`, `GBCModel`, copied unchanged). Every
`claim...` below is a proposition, not a proof. -/

namespace Nightfall.DistanceSaturation

open Nightfall.GBC

abbrev Code (ι : Type*) := Submodule (ZMod 2) (Word ι)

section Defs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Hamming weight. -/
def wt (x : Word ι) : ℕ := (diffSites x 0).card

/-- Minimum distance: the least weight of a nonzero codeword. -/
noncomputable def minDist (C : Code ι) : ℕ :=
  sInf {w | ∃ c ∈ C, c ≠ 0 ∧ wt c = w}

/-- The amplitude `2^(-r/2) ζ(c)` on the code, and zero off it. -/
noncomputable def phaseAmplitude (C : Code ι) (ζ : Word ι → ℂ) (x : Word ι) : ℂ := by
  classical
  exact if x ∈ C then
    ((Real.sqrt (2 ^ Module.finrank (ZMod 2) C) : ℝ) : ℂ)⁻¹ * ζ x else 0

/-- The density matrix of the phase memory `ψ_ζ`. -/
noncomputable def phaseMemory (C : Code ι) (ζ : Word ι → ℂ) : Op ι :=
  fun x y => phaseAmplitude C ζ x * star (phaseAmplitude C ζ y)

/-- `K(ψ)`: the least `k` at which the state is determined among all density
matrices by its marginals on at most `k` sites. -/
noncomputable def detOrder (M : Op ι) : ℕ := sInf {k | UDA k M}

/-- Minimum-weight codewords. -/
def IsMinWord (C : Code ι) (c : Word ι) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ wt c = minDist C

/-- Distance saturation, for a code of positive dimension. -/
structure DistanceSaturated (C : Code ι) : Prop where
  nontrivial : C ≠ ⊥
  minWords_span : Submodule.span (ZMod 2) {c | IsMinWord C c} = C
  minWords_meet : ∀ g, IsMinWord C g → ∀ c ∈ C, c ≠ 0 → ∃ i, g i ≠ 0 ∧ c i ≠ 0

/-- The product word `u ⊗ v`. -/
def prodWord (u : Word ι) (v : Word κ) : Word (ι × κ) := fun p => u p.1 * v p.2

/-- The product code: the span of all product words. -/
def tensorCode (C₁ : Code ι) (C₂ : Code κ) : Code (ι × κ) :=
  Submodule.span (ZMod 2) {w | ∃ u ∈ C₁, ∃ v ∈ C₂, prodWord u v = w}

/-- The dual code for the standard bilinear form. -/
def dualCode (C : Code ι) : Code ι where
  carrier := {v | ∀ c ∈ C, ∑ i, v i * c i = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro a b ha hb c hc
    have h1 := ha c hc
    have h2 := hb c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  smul_mem' := by
    intro t a ha c hc
    have h1 := ha c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]

/-- `h_D`: the least `w` such that dual words of weight at most `w` span the dual. -/
noncomputable def dualOrder (C : Code ι) : ℕ :=
  sInf {w | Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ w} = dualCode C}

end Defs

/-- DS(a). The middle clause says that the determination order is attained, so the
bound is not an artefact of the infimum of an empty set. -/
def claimDSa : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (ζ : Word ι → ℂ),
    C ≠ ⊥ → (∀ c ∈ C, ‖ζ c‖ = 1) →
      minDist C ≤ detOrder (phaseMemory C ζ) ∧
      UDA (detOrder (phaseMemory C ζ)) (phaseMemory C ζ) ∧
      ∀ k < minDist C, ¬ UDA k (phaseMemory C ζ)

/-- Distance of a product code. -/
def claimTensorDistance : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), C₁ ≠ ⊥ → C₂ ≠ ⊥ →
      minDist (tensorCode C₁ C₂) = minDist C₁ * minDist C₂

/-- The minimum-weight words of a product code are exactly the products of
minimum-weight words. -/
def claimTensorMinWords : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), C₁ ≠ ⊥ → C₂ ≠ ⊥ → ∀ w : Word (ι × κ),
      IsMinWord (tensorCode C₁ C₂) w ↔
        ∃ u v, IsMinWord C₁ u ∧ IsMinWord C₂ v ∧ prodWord u v = w

/-- Dual generation order of a product code; no saturation hypothesis is needed. -/
def claimTensorDualOrder : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ),
      dualOrder (tensorCode C₁ C₂) ≤ max (dualOrder C₁) (dualOrder C₂)

/-- DS(c), the three displayed bullets. The "Hence" sentence of the source also uses
DS(b) and is not part of this proposition. -/
def claimDSc : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), DistanceSaturated C₁ → DistanceSaturated C₂ →
      DistanceSaturated (tensorCode C₁ C₂) ∧
      minDist (tensorCode C₁ C₂) = minDist C₁ * minDist C₂ ∧
      dualOrder (tensorCode C₁ C₂) ≤ max (dualOrder C₁) (dualOrder C₂)

end Nightfall.DistanceSaturation
