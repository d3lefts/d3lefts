import DSStatements

/-! # The spanning-weight lower bound: definitions and frozen propositions

Every phase memory of a binary code `C` needs marginals of order at least the spanning
weight `σ(C)`. States, marginals, UDA and the determination order are those of the
Geometry Before Coherence model and of Theorem DS (`GBCFiniteCore`, `GBCModel` and
`DSStatements`, copied unchanged). Every `claim...` is a proposition, not a proof. -/

namespace Nightfall.SpanWeight

open Nightfall.GBC Nightfall.DistanceSaturation

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `σ(C)`: the least `w` such that the codewords of weight at most `w` span `C`. -/
noncomputable def spanWeight (C : Code ι) : ℕ :=
  sInf {w | Submodule.span (ZMod 2) {c | c ∈ C ∧ wt c ≤ w} = C}

/-- Relative distance: the least weight of a codeword of `C` outside `H`. -/
noncomputable def relDist (C H : Code ι) : ℕ :=
  sInf {w | ∃ c ∈ C, c ∉ H ∧ wt c = w}

end Defs

/-- The lower bound, for every code and every phase. -/
def claimSpanLower : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (ζ : Word ι → ℂ),
    (∀ c ∈ C, ‖ζ c‖ = 1) →
      spanWeight C ≤ detOrder (phaseMemory C ζ) ∧
      ∀ k < spanWeight C, ¬ UDA k (phaseMemory C ζ)

/-- The obstruction is another phase memory on the same code, not a mixed state. -/
def claimPhaseTwin : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (ζ : Word ι → ℂ),
    (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ k < spanWeight C,
      ∃ ζ' : Word ι → ℂ, (∀ c ∈ C, ‖ζ' c‖ = 1) ∧
        marginalAgreement k (phaseMemory C ζ) (phaseMemory C ζ') ∧
        phaseMemory C ζ' ≠ phaseMemory C ζ

/-- `σ` is the largest relative distance over the hyperplanes of `C`. -/
def claimHyperplane : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ →
    IsGreatest {m | ∃ H : Code ι, H ⋖ C ∧ relDist C H = m} (spanWeight C)

/-- `σ` bounds the relative distance of every proper subcode. -/
def claimSubcode : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C H : Code ι), H < C →
    relDist C H ≤ spanWeight C

/-- `d ≤ σ`, with equality for distance-saturated codes. -/
def claimDistance : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ →
    minDist C ≤ spanWeight C ∧ (DistanceSaturated C → spanWeight C = minDist C)

end Nightfall.SpanWeight
