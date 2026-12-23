import SWTensorStatements
import GSFoldIdeal

/-! # The exact law on reached codes: definitions and frozen propositions

Codes, phase memories, determination orders, `spanWeight`, `dualOrder` and `Reached` are
those of the determination-order development, copied unchanged. Every `claim...` is a
proposition, not a proof. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates that are not identically zero on the code. -/
noncomputable def activeSites (C : Code ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ c ∈ C, c i ≠ 0)

/-- The nonzero coordinates of `C` carry the `[3,2,2]` pattern: dimension two and exactly
three coordinates that are not identically zero. -/
def Carries322 (C : Code ι) : Prop :=
  Module.finrank (ZMod 2) C = 2 ∧ (activeSites C).card = 3

/-- A codeword as a real `0/1` vector. -/
def realWord (x : Word ι) : ι → ℝ := fun i => if x i = 0 then 0 else 1

/-- The diagonal of the local unitary `⊗ᵢ diag(1, tᵢ)`. -/
noncomputable def localPhase (t : ι → ℂ) (x : Word ι) : ℂ :=
  ∏ i, if x i = 0 then 1 else t i

/-- The sign character `x ↦ (-1)^(u·x)`. -/
noncomputable def signChar (u x : Word ι) : ℂ := if ∑ i, u i * x i = 0 then 1 else -1

end Defs

/-- Theorem 3.8: on a reached code the dual spanning weight never exceeds the spanning
weight, except on the `[3,2,2]` pattern, where they are 3 and 2. -/
def claimDualNeverBinds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    (¬ Carries322 C → dualOrder C ≤ spanWeight C) ∧
    (Carries322 C → spanWeight C = 2 ∧ dualOrder C = 3)

/-- Remark 7.8, for every code: the constant phase and every sign character have order
exactly `max(h_D, σ)`. -/
def claimConstantPhase : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι),
    detOrder (phaseMemory C (fun _ => 1)) = max (dualOrder C) (spanWeight C) ∧
    ∀ u : Word ι,
      detOrder (phaseMemory C (signChar u)) = max (dualOrder C) (spanWeight C)

/-- Proposition 7.9: if the codewords are affinely independent over the reals, every phase
is a global phase times a local unitary phase, and its order is `max(h_D, σ)`. -/
def claimRigidity : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι),
    AffineIndependent ℝ (fun c : C => realWord (c : Word ι)) →
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      (∃ (θ : ℂ) (t : ι → ℂ), ‖θ‖ = 1 ∧ (∀ i, ‖t i‖ = 1) ∧
        ∀ c ∈ C, ζ c = θ * localPhase t c) ∧
      detOrder (phaseMemory C ζ) = max (dualOrder C) (spanWeight C)

/-- Theorem 7.10, the exact law. -/
def claimExactLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      (¬ Carries322 C → detOrder (phaseMemory C ζ) = spanWeight C) ∧
      (Carries322 C → detOrder (phaseMemory C ζ) = 3) ∧
      (Intersecting C → Module.finrank (ZMod 2) C ≤ detOrder (phaseMemory C ζ))

/-- The equivalence of Theorem 8.1 for every reached code. -/
def claimCriterionReached : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ((∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
        detOrder (phaseMemory C ζ) = minDist C) ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C)) ∧
    (worstOrder C = minDist C ↔
      (spanWeight C = minDist C ∧ dualOrder C ≤ minDist C))

/-- `t` is the certificate threshold of the code with generator matrix `G`: the largest `t`
such that the products of `a` distinct coordinate forms generate `𝔪^a` for all
`1 ≤ a ≤ t`. -/
def IsCertThreshold {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (G : Fin r → ι → ZMod 2) (t : ℕ) : Prop :=
  IsGreatest {s | ∀ a, 1 ≤ a → a ≤ s →
    Nightfall.Flagship.foldIdeal G Finset.univ a =
      Nightfall.Flagship.originIdeal (Fin r) (ZMod 2) ^ a} t

/-- Corollary 8.2. The certificate threshold exists and is `d`; off `[3,2,2]` every phase is
determined there iff the minimum-weight words span; on `[3,2,2]` no phase is. -/
def claimCertificates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) (ZMod 2) C),
      IsCertThreshold (fun j => (b j : Word ι)) (minDist C) ∧
      ∀ t, IsCertThreshold (fun j => (b j : Word ι)) t →
        (¬ Carries322 C →
          ((∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) → detOrder (phaseMemory C ζ) = t) ↔
            spanWeight C = minDist C) ∧
          (spanWeight C = minDist C ↔
            Submodule.span (ZMod 2) {c | IsMinWord C c} = C)) ∧
        (Carries322 C → t = 2 ∧ ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
          ¬ UDA t (phaseMemory C ζ))

/-- Proposition 9.3: products of reached codes are reached, with the resulting order. -/
def claimTensorReached : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C₁ : Code ι) (C₂ : Code κ), C₁ ≠ ⊥ → C₂ ≠ ⊥ → Reached C₁ → Reached C₂ →
      Reached (tensorCode C₁ C₂) ∧
      (¬ Carries322 (tensorCode C₁ C₂) → ∀ ζ : Word (ι × κ) → ℂ,
        (∀ c ∈ tensorCode C₁ C₂, ‖ζ c‖ = 1) →
          detOrder (phaseMemory (tensorCode C₁ C₂) ζ) = spanWeight C₁ * spanWeight C₂)

/-- Example 7.7: on the full code of length two the sign phase `(-1)^(x₀x₁)` has order 2,
although `max(σ, h_D) = 1`, so the hypothesis `Reached` cannot be dropped. -/
def claimHypothesisNeeded : Prop :=
  spanWeight (⊤ : Code (Fin 2)) = 1 ∧ dualOrder (⊤ : Code (Fin 2)) = 0 ∧
    ¬ Reached (⊤ : Code (Fin 2)) ∧
    detOrder (phaseMemory (⊤ : Code (Fin 2))
      (fun x => if x 0 * x 1 = 0 then 1 else -1)) = 2

end Nightfall.GeometryOfStatistics
