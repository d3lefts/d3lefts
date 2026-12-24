import Mathlib

/-! # Traffic: Theorem 5.2 and Sections 8.1, 8.2 (definitions and statements) -/

namespace Nightfall.Realization

/-- Entrywise positive part. -/
def posPart' {C : Type} (J : C → C → ℝ) : C → C → ℝ := fun c d => max (J c d) 0

/-- **Theorem 5.2.** Row is the destination, column the source. -/
def claim_5_2 : Prop :=
  ∀ (C : Type) (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
    (∀ F : C → C → ℝ, (∀ c d, 0 ≤ F c d) → (∀ c, F c c = 0) →
      (∀ c d, c ≠ d → F c d - F d c = J c d) →
      ∃ S : C → C → ℝ, (∀ c d, F c d = posPart' J c d + S c d) ∧ (∀ c d, S c d = S d c) ∧
        (∀ c d, 0 ≤ S c d) ∧ ∀ c, S c c = 0) ∧
    ∀ S : C → C → ℝ, (∀ c d, S c d = S d c) → (∀ c d, 0 ≤ S c d) → (∀ c, S c c = 0) →
      let F := fun c d => posPart' J c d + S c d
      (∀ c d, 0 ≤ F c d) ∧ (∀ c, F c c = 0) ∧ (∀ c d, F c d - F d c = J c d) ∧
      ((∀ c d, c ≠ d → F c d * F d c = 0) ↔ ∀ c d, S c d = 0) ∧
      ((∀ c d, c ≠ d → F c d * F d c = 0) →
        ∀ c d, F c d = max (J c d) 0 ∧ F d c = max (J d c) 0 ∧ F d c = max (-J c d) 0)

open Classical in
/-- Aggregation of a matrix over the blocks of `π`, (8.1). -/
noncomputable def agg {C A : Type} [Fintype C] (π : C → A) (M : C → C → ℝ) : A → A → ℝ :=
  fun a b => ∑ c, ∑ d, if π c = a ∧ π d = b then M c d else 0

/-- The traffic defect, (8.3). -/
noncomputable def Gam {C A : Type} [Fintype C] (π : C → A) (J : C → C → ℝ) : A → A → ℝ :=
  fun a b => (agg π (fun c d => |J c d|) a b - |agg π J a b|) / 2

/-- **Proposition 8.1.** -/
def claim_8_1 : Prop :=
  ∀ (C A B : Type) [Fintype C] [Fintype A] (π : C → A) (ρ : A → B) (J S : C → C → ℝ),
    (∀ c d, J c d = -J d c) → (∀ c d, S c d = S d c) → (∀ c d, 0 ≤ S c d) → (∀ c, S c c = 0) →
    let F := fun c d => posPart' J c d + S c d
    let S' := fun a b => agg π S a b + Gam π J a b
    (∀ a b, a ≠ b → agg π F a b = max (agg π J a b) 0 + agg π S a b + Gam π J a b) ∧
    (∀ a b, Gam π J a b = Gam π J b a ∧ 0 ≤ Gam π J a b) ∧
    (∀ x y, x ≠ y → Gam (ρ ∘ π) J x y = agg ρ (Gam π J) x y + Gam ρ (agg π J) x y) ∧
    (∀ a b, a ≠ b → agg π F a b = posPart' (agg π J) a b + S' a b) ∧
    (∀ a b, S' a b = S' b a ∧ 0 ≤ S' a b) ∧
    ∀ x y, x ≠ y → agg (ρ ∘ π) F x y = max (agg ρ (agg π J) x y) 0 +
      (agg ρ (agg π S) x y + agg ρ (Gam π J) x y + Gam ρ (agg π J) x y)

/-- **Theorem 8.2.** -/
def claim_8_2 : Prop :=
  (∀ (C A : Type) [Fintype C] (π : C → A) (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
    ∀ a b, a ≠ b →
      min (agg π (posPart' J) a b) (agg π (posPart' J) b a) = Gam π J a b ∧
      agg π (posPart' J) a b = max (agg π J a b) 0 +
        min (agg π (posPart' J) a b) (agg π (posPart' J) b a) ∧
      agg π (posPart' J) a b - agg π (posPart' J) b a = agg π J a b) ∧
  ∃ (J : Fin 3 → Fin 3 → ℝ) (π : Fin 3 → Fin 2), (∀ c d, J c d = -J d c) ∧
    agg π (posPart' J) 0 1 * agg π (posPart' J) 1 0 ≠ 0

end Nightfall.Realization
