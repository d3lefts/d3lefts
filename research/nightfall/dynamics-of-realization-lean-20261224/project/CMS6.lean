import DRS5
import DRS8
import DRS12

/-! # Monograph Sections 6.1, 8.1, 8.2, 10.1 and 11.4: the traffic calculus (statements) -/

open MeasureTheory Set

namespace Nightfall.Monograph

open Nightfall.Realization

/-- `J⁺`. -/
abbrev jpos {C : Type} (J : C → C → ℝ) : C → C → ℝ := posPart' J

/-- **Theorem 6.1.** The fibre `L(J) = J⁺ + S₊`, uniqueness of the residual, and the four
equivalent descriptions of `J⁺`; the total intensity; and the two-state example with zero current. -/
def claim_6_1 : Prop :=
  (∀ (C : Type) [Fintype C] [DecidableEq C] (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
    (∀ F, Admissible J F ↔ ∃ S : C → C → ℝ, (∀ c d, S c d = S d c) ∧ (∀ c d, 0 ≤ S c d) ∧
      (∀ c, S c c = 0) ∧ ∀ c d, F c d = jpos J c d + S c d) ∧
    ∀ F, Admissible J F →
      (∀ S : C → C → ℝ, (∀ c d, S c d = S d c) → (∀ c, S c c = 0) →
        (∀ c d, F c d = jpos J c d + S c d) → ∀ c d, c ≠ d → S c d = min (F c d) (F d c)) ∧
      (∀ c d, jpos J c d ≤ F c d) ∧
      ∑ c, ∑ d, F c d = 1 / 2 * ∑ c, ∑ d, |J c d| + ∑ c, ∑ d, min (F c d) (F d c) ∧
      (F = jpos J ↔ ∀ c d, c ≠ d → ¬ (0 < F c d ∧ 0 < F d c)) ∧
      (F = jpos J ↔ ∀ G, Admissible J G → ∑ c, ∑ d, F c d ≤ ∑ c, ∑ d, G c d) ∧
      (F = jpos J ↔ ∀ G, Admissible J G → ∀ c d, F c d ≤ G c d) ∧
      (F = jpos J ↔ ∀ G G' : C → C → ℝ, (∀ c d, 0 ≤ G c d ∧ G c d ≤ F c d) →
        (∀ c d, 0 ≤ G' c d ∧ G' c d ≤ F c d) →
        (∀ c d, G c d - G d c = G' c d - G' d c) → G = G')) ∧
  ∀ s : ℝ, 0 ≤ s → Admissible (fun _ _ : Fin 2 => 0) fun c d => if c = d then 0 else s

/-- Minimal event intensity of a coarse current: half the sum of `|J_{ab}|` over ordered pairs of
distinct labels, which is the sum over unordered pairs. -/
noncomputable def intensity {A : Type} [Fintype A] [DecidableEq A] (J : A → A → ℝ) : ℝ :=
  1 / 2 * ∑ a, ∑ b ∈ Finset.univ.erase a, |J a b|

/-- **Theorem 8.1.** The second part is stated for a partition `π` followed by a coarser one `η`. -/
def claim_8_1 : Prop :=
  ∀ (C A B : Type) [Fintype C] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (π : C → A)
    (η : A → B) (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
    (∀ a b, a ≠ b → agg π (jpos J) a b = max (agg π J a b) 0 + Gam π J a b ∧
      Gam π J a b = (agg π (fun c d => |J c d|) a b - |agg π J a b|) / 2 ∧
      Gam π J a b = Gam π J b a ∧ 0 ≤ Gam π J a b ∧
      (Gam π J a b = 0 ↔ (∀ c d, π c = a → π d = b → 0 ≤ J c d) ∨
        ∀ c d, π c = a → π d = b → J c d ≤ 0)) ∧
    intensity (agg π J) - intensity (agg (η ∘ π) J) =
      1 / 2 * ∑ a, ∑ b ∈ (Finset.univ.erase a).filter (fun b => η a = η b), |agg π J a b| +
        ∑ x, ∑ y ∈ Finset.univ.erase x, Gam η (agg π J) x y ∧
    intensity (agg (η ∘ π) J) ≤ intensity (agg π J)

/-- **Theorem 8.2.** -/
def claim_8_2 : Prop :=
  ∀ (C A B : Type) [Fintype C] [Fintype A] (π : C → A) (η : A → B) (J S : C → C → ℝ),
    (∀ c d, J c d = -J d c) → (∀ c d, S c d = S d c) → (∀ c d, 0 ≤ S c d) →
    let F := fun c d => jpos J c d + S c d
    let S' := fun a b => agg π S a b + Gam π J a b
    (∀ a b, a ≠ b → agg π F a b = max (agg π J a b) 0 + S' a b ∧ S' a b = S' b a ∧ 0 ≤ S' a b ∧
      min (agg π F a b) (agg π F b a) = S' a b ∧
      (agg π F a b = max (agg π J a b) 0 ↔ agg π S a b = 0 ∧
        ((∀ c d, π c = a → π d = b → 0 ≤ J c d) ∨ ∀ c d, π c = a → π d = b → J c d ≤ 0))) ∧
    ∀ x y, x ≠ y → Gam (η ∘ π) J x y = agg η (Gam π J) x y + Gam η (agg π J) x y

/-- The traffic rule `F^α`. -/
noncomputable def fal (α j : ℝ) : ℝ := max j 0 + α * |j|

/-- **Definition 10.1.** -/
def EdgeRule (f : ℝ → ℝ) : Prop :=
  (∀ j, 0 ≤ f j) ∧ (∀ l j, 0 ≤ l → f (l * j) = l * f j) ∧ ∀ j, f j - f (-j) = j

/-- **Theorem 10.2.** -/
def claim_10_2 : Prop :=
  (∀ f, EdgeRule f ↔ ∃ α, 0 ≤ α ∧ f = fal α) ∧
  (∀ α β, fal α = fal β → α = β) ∧
  ∀ α : ℝ, 0 ≤ α → fal α 0 = 0 ∧
    (∀ (C : Type) [Fintype C] (J : C → C → ℝ), (∀ c d, J c d = -J d c) →
      Admissible J (fun c d => fal α (J c d)) ∧
      (∀ c d, fal α (-J c d) = fal α (J d c)) ∧
      (∀ (σ : Equiv.Perm C) c d, fal α ((fun c d => J (σ c) (σ d)) c d) =
        (fun c d => fal α (J c d)) (σ c) (σ d)) ∧
      ∑ c, ∑ d, fal α (J c d) = (1 + 2 * α) * (1 / 2 * ∑ c, ∑ d, |J c d|)) ∧
    ((∀ j, fal α j * fal α (-j) = 0) ↔ α = 0)

/-- **Proposition 11.4.** In (iii) the current-supported representatives are those with no traffic
where the current vanishes. The last part is constancy of the charge along the paths of any model
whose representative has no symmetric traffic between different charges. -/
def claim_11_4 : Prop :=
  (∀ (𝒞 H : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ħ : ℝ) (R : Resolution 𝒞 H) (Ham : H →L[ℂ] H) (q : 𝒞 → ℝ), 0 < ħ →
    (∀ x y, inner ℂ (Ham x) y = inner ℂ x (Ham y)) →
    let i := ∀ x, Ham (∑ c, (q c : ℂ) • R.P c x) = ∑ c, (q c : ℂ) • R.P c (Ham x)
    let ii := ∀ c d, q c ≠ q d → ∀ ψ, curr ħ R Ham ψ c d = 0
    let iii := ∀ (ψ : H) (F : 𝒞 → 𝒞 → ℝ), Admissible (curr ħ R Ham ψ) F →
      (∀ c d, curr ħ R Ham ψ c d = 0 → F c d = 0) →
      ∀ c d, q c ≠ q d → 0 < bornW R ψ c → 0 < bornW R ψ d → F c d = 0
    let iii' := ∀ ψ : H, ∀ c d, q c ≠ q d → 0 < bornW R ψ c → 0 < bornW R ψ d →
      jpos (curr ħ R Ham ψ) c d = 0
    (i ↔ ii) ∧ (i ↔ iii) ∧ (i ↔ iii')) ∧
  ∀ (𝒞 H Ω : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω) (q : 𝒞 → ℝ),
    (∀ t ∈ Icc 0 M.T, ∀ x, M.Ham t (∑ c, (q c : ℂ) • M.R.P c x) =
      ∑ c, (q c : ℂ) • M.R.P c (M.Ham t x)) →
    (∀ t ∈ Icc 0 M.T, ∀ c d, q c ≠ q d → min (M.F c d t) (M.F d c t) = 0) →
    ∀ᵐ ω ∂M.μ, ∀ t ∈ Icc 0 M.T, q (M.X t ω) = q (M.X 0 ω)

end Nightfall.Monograph
