import GBCModel

/-! # Theorem DS: definitions and frozen propositions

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

/-- A Clifford phase in the sense of *Branch to Find, Magic to Hide*: a unit scalar
times `i^Q` with `Q` a `ZMod 4`-valued quadratic form on the code. -/
def IsCliffordPhase (C : Code ι) (ζ : Word ι → ℂ) : Prop :=
  ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∃ (Q : C → ZMod 4) (β : C →ₗ[ZMod 2] C →ₗ[ZMod 2] ZMod 2),
    Q 0 = 0 ∧ (∀ x y, Q (x + y) = Q x + Q y + 2 * ((β x y).val : ZMod 4)) ∧
    ∀ x : C, ζ x = θ * Complex.I ^ (Q x).val

/-- `K_s(C)`: the worst determination order over all phases. -/
noncomputable def worstOrder (C : Code ι) : ℕ :=
  sSup {k | ∃ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) ∧ detOrder (phaseMemory C ζ) = k}

/-- `K_Cl(C)`: the worst determination order over Clifford phases. -/
noncomputable def cliffordOrder (C : Code ι) : ℕ :=
  sSup {k | ∃ ζ : Word ι → ℂ, IsCliffordPhase C ζ ∧ detOrder (phaseMemory C ζ) = k}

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

/-- The constant phase needs order at least `max(h_D, d)`, for every nonzero code. -/
def claimUniformLower : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ →
    max (dualOrder C) (minDist C) ≤ detOrder (phaseMemory C (fun _ => 1))

/-- DS(b). -/
def claimDSb : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), DistanceSaturated C →
    cliffordOrder C = max (dualOrder C) (minDist C) ∧
    worstOrder C = max (dualOrder C) (minDist C) ∧
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      UDA (max (dualOrder C) (minDist C)) (phaseMemory C ζ)

/-- The "Hence" sentence of DS(c), for two factors. -/
def claimTensorOrder : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), DistanceSaturated C₁ → DistanceSaturated C₂ →
      max (dualOrder C₁) (dualOrder C₂) ≤ minDist C₁ * minDist C₂ →
      worstOrder (tensorCode C₁ C₂) = minDist C₁ * minDist C₂ ∧
      cliffordOrder (tensorCode C₁ C₂) = minDist C₁ * minDist C₂

/-- DS(c), the three displayed bullets. -/
def claimDSc : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), DistanceSaturated C₁ → DistanceSaturated C₂ →
      DistanceSaturated (tensorCode C₁ C₂) ∧
      minDist (tensorCode C₁ C₂) = minDist C₁ * minDist C₂ ∧
      dualOrder (tensorCode C₁ C₂) ≤ max (dualOrder C₁) (dualOrder C₂)

end Nightfall.DistanceSaturation
