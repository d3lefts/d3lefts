import DRS5
import DRS8

/-! # Sections 8.3 and 8.4: lumpability and the two-time law (statements) -/

open MeasureTheory Set Filter

namespace Nightfall.Realization

/-- Strong lumpability of constant rates `q` for the partition `π`: one family of coarse rates
such that, for every process with rates `q` and every initial law, the projected process is a jump
process with those coarse rates with respect to its own past. -/
def StrongLump {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    (q : 𝒞 → 𝒞 → ℝ) (π : 𝒞 → 𝒜) : Prop :=
  ∃ q' : 𝒜 → 𝒜 → ℝ, (∀ a b, 0 ≤ q' a b) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
      (X : ℝ → Ω → 𝒞), 0 < T → JumpProcess T (fun c d _ => q c d) μ X →
        JumpProcess T (fun a b _ => q' a b) μ fun t ω => π (X t ω)

/-- The summed rate from `d` into the sector `a`. -/
def outRate {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒜] (q : 𝒞 → 𝒞 → ℝ) (π : 𝒞 → 𝒜) (a : 𝒜)
    (d : 𝒞) : ℝ := ∑ c ∈ Finset.univ.filter fun c => π c = a, q c d

/-- **Proposition 8.3.** Necessity uses the classical existence theorem `JumpExistence` to start
the process at a point. The last part is the example of a lumpable minimal process whose coarse
rates differ from the recomputed minimal rates. -/
def claim_8_3 : Prop :=
  (∀ (𝒞 𝒜 : Type) [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜] (q : 𝒞 → 𝒞 → ℝ)
    (π : 𝒞 → 𝒜), (∀ c d, 0 ≤ q c d) →
    let crit := ∀ a b, a ≠ b → ∀ d d', π d = b → π d' = b → outRate q π a d = outRate q π a d'
    (crit → StrongLump q π) ∧ (JumpExistence → StrongLump q π → crit)) ∧
  ∃ (J : Fin 4 → Fin 4 → ℝ) (π : Fin 4 → Fin 2), (∀ c d, J c d = -J d c) ∧
    (∀ c, ∑ d, J c d = 0) ∧
    let q := fun c d => posPart' J c d / (1 / 4)
    (∀ a b, a ≠ b → ∀ d d', π d = b → π d' = b → outRate q π a d = outRate q π a d') ∧
    ∀ a b, a ≠ b → (∀ d, π d = b → outRate q π a d = 4) ∧ max (agg π J a b) 0 / (1 / 2) = 0

/-- Joint law of the coarse label at time `s` (value `b`) and at time `s + δ` (value `a`). -/
noncomputable def jointLaw {Ω 𝒜 : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℝ → Ω → 𝒜)
    (s δ : ℝ) (a b : 𝒜) : ℝ := μ.real {ω | Y s ω = b ∧ Y (s + δ) ω = a}

/-- Total variation distance of two laws on pairs of labels. -/
noncomputable def tvPair {𝒜 : Type} [Fintype 𝒜] (P Q : 𝒜 → 𝒜 → ℝ) : ℝ :=
  1 / 2 * ∑ a, ∑ b, |P a b - Q a b|

/-- **Theorem 8.4.** `X` is the fine process with minimal traffic `J⁺` at time `t`, `Y` the coarse
comparison process started from the coarse weights at time `t` with the recomputed minimal rates. -/
def claim_8_4 : Prop :=
  ∀ (𝒞 𝒜 Ω Ω' : Type) [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [LinearOrder 𝒜]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (T T' t : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ)
    (X : ℝ → Ω → 𝒞) (Y : ℝ → Ω' → 𝒜) (π : 𝒞 → 𝒜) (J : 𝒞 → 𝒞 → ℝ),
    0 ≤ t → t < T → 0 < T' → (∀ c d, J c d = -J d c) →
    JumpProcess T q μ X →
    (∀ c d, c ≠ d → ContinuousWithinAt (q c d) (Icc t T) t) →
    (∀ c d, c ≠ d → q c d t * μ.real {ω | X t ω = d} = posPart' J c d) →
    let w : 𝒜 → ℝ := fun a => μ.real {ω | π (X t ω) = a}
    JumpProcess T' (fun a b _ => max (agg π J a b) 0 / w b) ν Y →
    (∀ a, ν.real {ω | Y 0 ω = a} = w a) →
    let D := fun δ => tvPair (jointLaw μ (fun s ω => π (X s ω)) t δ) (jointLaw ν Y 0 δ)
    let Γ := ∑ a, ∑ b ∈ Finset.univ.filter fun b => a < b, Gam π J a b
    (∀ a b, a ≠ b → Tendsto (fun δ => (jointLaw μ (fun s ω => π (X s ω)) t δ a b -
      jointLaw ν Y 0 δ a b) / δ) (nhdsWithin 0 (Ioi 0)) (nhds (Gam π J a b))) ∧
    Tendsto (fun δ => D δ / δ) (nhdsWithin 0 (Ioi 0)) (nhds (2 * Γ)) ∧
    ((∃ L, ∀ c d, c ≠ d → ∀ r ∈ Icc t T, |q c d r - q c d t| ≤ L * (r - t)) →
      ∃ K, ∀ δ, 0 < δ → t + δ ≤ T → δ ≤ T' → |D δ - 2 * δ * Γ| ≤ K * δ ^ 2)

end Nightfall.Realization
