import Mathlib

/-! # Section 10: coherence, complementarity, reversibility, causal order
(definitions and statements) -/

open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

variable {l m n κ : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype κ] [DecidableEq l]
  [DecidableEq m] [DecidableEq n]

/-- Trace norm: the sum of the singular values. -/
noncomputable def traceNorm (A : Matrix m n ℂ) : ℝ :=
  ∑ i, √((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Trace distance. -/
noncomputable def tDist (ρ σ : Matrix n n ℂ) : ℝ := traceNorm (ρ - σ) / 2

/-- The completely positive map with Kraus operators `K`. -/
def krausMap (K : κ → Matrix m n ℂ) (X : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ a, K a * X * (K a)ᴴ

/-- Kraus completeness: the map preserves the trace. -/
def Complete (K : κ → Matrix m n ℂ) : Prop := ∑ a, (K a)ᴴ * K a = 1

/-- Completely positive trace-preserving maps, in Kraus form. -/
def IsCPTP (Φ : Matrix n n ℂ → Matrix m m ℂ) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix m n ℂ), Complete K ∧ Φ = krausMap K

/-- Density operators. -/
def IsState (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- `|v⟩⟨v|`. -/
def ketbra (v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star v)

/-- **Theorem 10.1.** -/
def claim_10_1 : Prop :=
  (∀ (n : Type) [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (ρ σ : Matrix n n ℂ),
    U ∈ Matrix.unitaryGroup n ℂ → tDist (U * ρ * Uᴴ) (U * σ * Uᴴ) = tDist ρ σ) ∧
  ∀ (n m : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (U : Matrix n n ℂ)
    (Φ : Matrix n n ℂ → Matrix m m ℂ) (ρ σ : Matrix n n ℂ), U ∈ Matrix.unitaryGroup n ℂ →
    IsCPTP Φ → IsState ρ → IsState σ →
      tDist (Φ (U * ρ * Uᴴ)) (Φ (U * σ * Uᴴ)) ≤ tDist (U * ρ * Uᴴ) (U * σ * Uᴴ) ∧
      tDist (Φ (U * ρ * Uᴴ)) (Φ (U * σ * Uᴴ)) ≤ tDist ρ σ

section Instrument
variable {E 𝒜 : Type} [Fintype E] [DecidableEq E] [Fintype 𝒜]

/-- The flagged direct-sum output `⊕_e R_e(ρ)` of the instrument with Kraus operators
`K_{e,α}`. -/
def flagOut (K : E → 𝒜 → Matrix m n ℂ) (ρ : Matrix n n ℂ) : Matrix (m × E) (m × E) ℂ :=
  Matrix.blockDiagonal fun e => krausMap (K e) ρ

/-- Completeness of an instrument. -/
def InstrComplete (K : E → 𝒜 → Matrix m n ℂ) : Prop := ∑ e, ∑ α, (K e α)ᴴ * K e α = 1

/-- The record law on the input `|v⟩`. -/
def recLaw (K : E → 𝒜 → Matrix m n ℂ) (v : n → ℂ) (e : E) : ℝ :=
  (krausMap (K e) (ketbra v)).trace.re

/-- Total variation of the two record laws. -/
noncomputable def recTV (K : E → 𝒜 → Matrix m n ℂ) (v w : n → ℂ) : ℝ :=
  (∑ e, |recLaw K v e - recLaw K w e|) / 2

/-- `(|0⟩ + s|1⟩)/√2`. -/
noncomputable def phaseKet (s : ℂ) (v w : n → ℂ) : n → ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (v + s • w)

/-- `|0⟩, |1⟩` are orthogonal unit vectors. -/
def OrthoPair (v w : n → ℂ) : Prop := star v ⬝ᵥ v = 1 ∧ star w ⬝ᵥ w = 1 ∧ star v ⬝ᵥ w = 0

end Instrument

/-- **Theorem 10.2.** -/
def claim_10_2 : Prop :=
  (∀ (m n E 𝒜 : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype E]
    [DecidableEq E] [Fintype 𝒜] (K : E → 𝒜 → Matrix m n ℂ) (v w : n → ℂ),
    InstrComplete K → OrthoPair v w →
      tDist (flagOut K (ketbra (phaseKet 1 v w))) (flagOut K (ketbra (phaseKet (-1) v w))) ≤
        ∑ e, √(recLaw K v e * recLaw K w e) ∧
      ∑ e, √(recLaw K v e * recLaw K w e) ≤ √(1 - recTV K v w ^ 2)) ∧
  ∀ D : ℝ, 0 ≤ D → D ≤ 1 → ∃ K : Bool → Unit → Matrix (Fin 2) (Fin 2) ℂ,
    InstrComplete K ∧ OrthoPair ![1, 0] ![0, 1] ∧ recTV K ![1, 0] ![0, 1] = D ∧
      tDist (flagOut K (ketbra (phaseKet 1 ![1, 0] ![0, 1])))
          (flagOut K (ketbra (phaseKet (-1) ![1, 0] ![0, 1]))) =
        ∑ e, √(recLaw K ![1, 0] e * recLaw K ![0, 1] e) ∧
      ∑ e, √(recLaw K ![1, 0] e * recLaw K ![0, 1] e) = √(1 - D ^ 2)

/-- **Corollary 10.3.** -/
def claim_10_3 : Prop :=
  ∀ (m n E 𝒜 : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype E]
    [DecidableEq E] [Fintype 𝒜] (K : E → 𝒜 → Matrix m n ℂ) (v w : n → ℂ)
    (𝒱 : Matrix (m × E) (m × E) ℂ → Matrix n n ℂ),
    InstrComplete K → OrthoPair v w → IsCPTP 𝒱 →
      (1 - √(1 - recTV K v w ^ 2)) / 2 ≤
        max (tDist (𝒱 (flagOut K (ketbra (phaseKet 1 v w)))) (ketbra (phaseKet 1 v w)))
          (tDist (𝒱 (flagOut K (ketbra (phaseKet (-1) v w)))) (ketbra (phaseKet (-1) v w)))

/-- **Theorem 10.4**, with the Knill–Laflamme criterion proved, not assumed. -/
def claim_10_4 : Prop :=
  ∀ (l m n E 𝒜 : Type) [Fintype l] [DecidableEq l] [Nonempty l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype E] [DecidableEq E] [Fintype 𝒜] [DecidableEq 𝒜]
    (K : E → 𝒜 → Matrix m n ℂ) (J : Matrix n l ℂ), InstrComplete K → Jᴴ * J = 1 →
    ((∃ 𝒱 : Matrix (m × E) (m × E) ℂ → Matrix l l ℂ, IsCPTP 𝒱 ∧
        ∀ ρ : Matrix l l ℂ, IsState ρ → 𝒱 (flagOut K (J * ρ * Jᴴ)) = ρ) ↔
      ∃ c : E → 𝒜 → 𝒜 → ℂ, ∀ e α β, Jᴴ * (K e α)ᴴ * K e β * J = c e α β • 1) ∧
    ((∃ c : E → 𝒜 → 𝒜 → ℂ, ∀ e α β, Jᴴ * (K e α)ᴴ * K e β * J = c e α β • 1) →
      ∀ ρ σ : Matrix l l ℂ, IsState ρ → IsState σ → ∀ e,
        (krausMap (K e) (J * ρ * Jᴴ)).trace = (krausMap (K e) (J * σ * Jᴴ)).trace)

/-- Partial trace over the first factor. -/
def trA {A B : Type} [Fintype A] (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, X (a, b) (a, b')

/-- **Theorem 10.5.** -/
def claim_10_5 : Prop :=
  ∀ (A A' B κ : Type) [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype κ] (K : κ → Matrix A' A ℂ) (ρ : Matrix (A × B) (A × B) ℂ),
    Complete K → trA (krausMap (fun a => K a ⊗ₖ (1 : Matrix B B ℂ)) ρ) = trA ρ

/-- A linear extension of a finite partial order, as a list: every event occurs, and an earlier
entry is never above or equal to a later one. -/
def IsLinExt {E : Type} [PartialOrder E] (l : List E) : Prop :=
  l.Pairwise (fun a b => ¬ b ≤ a) ∧ ∀ e, e ∈ l

/-- **Theorem 10.6.** `cond` is the successor condition after an ordering of all events, `inst` the
composite unnormalized instrument. -/
def claim_10_6 : Prop :=
  ∀ (E Cond Inst : Type) [PartialOrder E] (cond : List E → Cond) (inst : List E → Inst),
    (∀ (l₁ : List E) (a b : E) (l₂ : List E), IsLinExt (l₁ ++ a :: b :: l₂) → ¬ a ≤ b → ¬ b ≤ a →
      cond (l₁ ++ a :: b :: l₂) = cond (l₁ ++ b :: a :: l₂) ∧
      inst (l₁ ++ a :: b :: l₂) = inst (l₁ ++ b :: a :: l₂)) →
    ∀ l l' : List E, IsLinExt l → IsLinExt l' → cond l = cond l' ∧ inst l = inst l'

end Nightfall.Realization
