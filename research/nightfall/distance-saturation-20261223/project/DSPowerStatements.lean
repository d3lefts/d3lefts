import DSStatements

/-! # The L-fold form of Theorem DS and the tensor powers of `[3,2,2]`

Definitions and frozen propositions; proofs are in the other `DS...` modules. -/

namespace Nightfall.DistanceSaturation

open Nightfall.GBC

/-- The product word `(p_i) ↦ ∏ u_i(p_i)`. -/
def prodPi {L : ℕ} {ι : Fin L → Type} (u : ∀ i, Word (ι i)) : Word (∀ i, ι i) :=
  fun p => ∏ i, u i (p i)

/-- The `L`-fold product code `C₁ ⊗ ⋯ ⊗ C_L`: the span of the product words. -/
def piCode {L : ℕ} {ι : Fin L → Type} (C : ∀ i, Code (ι i)) : Code (∀ i, ι i) :=
  Submodule.span (ZMod 2) {w | ∃ u : ∀ i, Word (ι i), (∀ i, u i ∈ C i) ∧ prodPi u = w}

/-- The `[3,2,2]` even-weight code. -/
def evenCode : Code (Fin 3) where
  carrier := {w | w 0 + w 1 + w 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    have h1 : a 0 + a 1 + a 2 = 0 := ha
    have h2 : b 0 + b 1 + b 2 = 0 := hb
    show (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
    linear_combination h1 + h2
  smul_mem' := by
    intro t a ha
    have h1 : a 0 + a 1 + a 2 = 0 := ha
    show t * a 0 + t * a 1 + t * a 2 = 0
    linear_combination t * h1

/-- DS(c) for any number of factors. -/
def claimPiSaturated : Prop :=
  ∀ (L : ℕ) (ι : Fin L → Type) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (C : ∀ i, Code (ι i)), (∀ i, DistanceSaturated (C i)) →
      DistanceSaturated (piCode C) ∧
      minDist (piCode C) = ∏ i, minDist (C i) ∧
      ∀ m, (∀ i, dualOrder (C i) ≤ m) → dualOrder (piCode C) ≤ m

/-- The "Hence" sentence of DS(c) for any number of factors. -/
def claimPiOrder : Prop :=
  ∀ (L : ℕ) (ι : Fin L → Type) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (C : ∀ i, Code (ι i)), (∀ i, DistanceSaturated (C i)) →
      (∀ i, dualOrder (C i) ≤ ∏ j, minDist (C j)) →
      worstOrder (piCode C) = ∏ i, minDist (C i) ∧
      cliffordOrder (piCode C) = ∏ i, minDist (C i)

/-- `[3,2,2]` is distance-saturated with `d = 2` and `h_D = 3`. Its own worst order is
`3`, not `2`: this is the case `L = 1`. -/
def claimEvenCode : Prop :=
  DistanceSaturated evenCode ∧ minDist evenCode = 2 ∧ dualOrder evenCode = 3 ∧
    worstOrder evenCode = 3 ∧ cliffordOrder evenCode = 3

/-- The Geometry Before Coherence code is the `L`-fold product of `[3,2,2]`. -/
def claimGBCCode : Prop :=
  ∀ L : ℕ, (piCode (fun _ : Fin L => evenCode) : Set (Word (Site L))) = code L

/-- The pure-state order theorem, exactly as stated in `GBCModel`: for `L ≥ 2` every
phase state on the code has determination order exactly `2^L`. -/
def claimGBCPureOrder : Prop := Nightfall.GBC.claimPureUDA

end Nightfall.DistanceSaturation
