import CMCell
import CMS6

/-! # Monograph Sections 8.2, 8.3 and 10.2: event laws at two times (statements)

Processes solve the martingale problem of `JumpProcess`. -/

open MeasureTheory Set Filter

namespace Nightfall.Monograph

open Nightfall.Realization

/-- Strong lumpability of constant rates for the partition `π`: one family of coarse rates such
that for every initial law the projected process is a jump process with those rates. -/
def StrongLump {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    (q : 𝒞 → 𝒞 → ℝ) (π : 𝒞 → 𝒜) : Prop :=
  ∃ q' : 𝒜 → 𝒜 → ℝ, (∀ a b, 0 ≤ q' a b) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
      (X : ℝ → Ω → 𝒞), 0 < T → JumpProcess T (fun c d _ => q c d) μ X →
        JumpProcess T (fun a b _ => q' a b) μ fun t ω => π (X t ω)

/-- The summed rate from `d` into the block `a`. -/
def outRate {𝒞 𝒜 : Type} [Fintype 𝒞] [DecidableEq 𝒜] (q : 𝒞 → 𝒞 → ℝ) (π : 𝒞 → 𝒜) (a : 𝒜)
    (d : 𝒞) : ℝ := ∑ c ∈ Finset.univ.filter fun c => π c = a, q c d

/-- **Section 8.2, lumpability.** Necessity starts the process at a point, by the classical
existence theorem. -/
def claim_8_lump : Prop :=
  ∀ (𝒞 𝒜 : Type) [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜] (q : 𝒞 → 𝒞 → ℝ)
    (π : 𝒞 → 𝒜), (∀ c d, 0 ≤ q c d) →
    let crit := ∀ a b, a ≠ b → ∀ d d', π d = b → π d' = b → outRate q π a d = outRate q π a d'
    (crit → StrongLump q π) ∧ (JumpExistence → StrongLump q π → crit)

/-- The generator of Example 8.3. -/
noncomputable def cycH (ħ b : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun c d => ((3 * ħ * b / 2 : ℝ) : ℂ) * Complex.I *
    (if c = d + 1 then 1 else if d = c + 1 then -1 else 0)

/-- The uniform vector. -/
noncomputable def unif3 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (1 / 3) : ℝ) : ℂ)

/-- Merge `{0,1}` and keep `{2}`. -/
def merge (c : Fin 3) : Fin 2 := if c = 2 then 1 else 0

/-- Joint law of the label at `s` (value `b`) and at `s + δ` (value `a`). -/
noncomputable def pairLaw {Ω 𝒜 : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℝ → Ω → 𝒜)
    (s δ : ℝ) (a b : 𝒜) : ℝ := μ.real {ω | Y s ω = b ∧ Y (s + δ) ω = a}

/-- Total variation distance of two laws on pairs of labels. -/
noncomputable def tvPair {𝒜 : Type} [Fintype 𝒜] (P Q : 𝒜 → 𝒜 → ℝ) : ℝ :=
  1 / 2 * ∑ a, ∑ b, |P a b - Q a b|

/-- **Example 8.3.** -/
def claim_8_3 : Prop :=
  ∀ ħ b : ℝ, 0 < ħ → 0 < b →
    let J := curr ħ (cellRes (Fin 3)) (matOp (cycH ħ b)) unif3
    let w := bornW (cellRes (Fin 3)) unif3
    (cycH ħ b).IsHermitian ∧ (∀ c, ∑ d, cycH ħ b c d = 0) ∧ matOp (cycH ħ b) unif3 = 0 ∧
    (∀ c, w c = 1 / 3) ∧
    (∀ c d, J c d = if c = d + 1 then b else if d = c + 1 then -b else 0) ∧
    (∀ c d, jpos J c d / w d = cycRate (3 * b) c d 0) ∧
    (∀ x y, agg merge J x y = 0) ∧ agg merge (jpos J) 0 1 = b ∧ agg merge (jpos J) 1 0 = b ∧
    Gam merge J 0 1 = b ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
      (X : ℝ → Ω → Fin 3), 0 < T → JumpProcess T (cycRate (3 * b)) μ X →
      (∀ c, μ.real {ω | X 0 ω = c} = 1 / 3) →
      (∀ t ∈ Icc 0 T, ∀ c, μ.real {ω | X t ω = c} = 1 / 3) ∧
      ∀ x y, x ≠ y → Tendsto (fun δ => pairLaw μ (fun t ω => merge (X t ω)) 0 δ x y / δ)
        (nhdsWithin 0 (Ioi 0)) (nhds b)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
      (Y : ℝ → Ω → Fin 2), 0 < T →
      JumpProcess T (fun x y _ => max (agg merge J x y) 0 / agg merge (fun c d =>
        if c = d then w d else 0) y y) μ Y →
      ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, Y t ω = Y 0 ω

/-- Local data at the time `t` of a process whose rates are continuous there and carry the traffic
`F`. -/
structure LocalTraffic {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ → Ω → 𝒞) (t : ℝ) (F : 𝒞 → 𝒞 → ℝ) : Prop where
  ex : ∃ (T : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ), 0 ≤ t ∧ t < T ∧ JumpProcess T q μ X ∧
    (∀ c d, c ≠ d → ContinuousWithinAt (q c d) (Icc t T) t) ∧
    ∀ c d, c ≠ d → q c d t * μ.real {ω | X t ω = d} = F c d

/-- **Proposition 8.4.** The sum over ordered pairs counts each unordered pair twice. -/
def claim_8_4 : Prop :=
  ∀ (𝒞 𝒜 Ω Ω' : Type) [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : ℝ → Ω → 𝒞) (Y : ℝ → Ω' → 𝒜)
    (t t' : ℝ) (π : 𝒞 → 𝒜) (J S : 𝒞 → 𝒞 → ℝ), (∀ c d, J c d = -J d c) →
    (∀ c d, S c d = S d c) → (∀ c d, 0 ≤ S c d) →
    LocalTraffic μ X t (fun c d => jpos J c d + S c d) → LocalTraffic ν Y t' (jpos (agg π J)) →
    (∀ a, ν.real {ω | Y t' ω = a} = μ.real {ω | π (X t ω) = a}) →
    let L := pairLaw μ (fun s ω => π (X s ω)) t
    let L' := pairLaw ν Y t'
    (∀ a b, a ≠ b → Tendsto (fun δ => (L δ a b - L' δ a b) / δ) (nhdsWithin 0 (Ioi 0))
      (nhds (agg π S a b + Gam π J a b))) ∧
    Tendsto (fun δ => tvPair (L δ) (L' δ) / δ) (nhdsWithin 0 (Ioi 0))
      (nhds (∑ b, ∑ a ∈ Finset.univ.erase b, (agg π S a b + Gam π J a b)))

/-- **Corollary 8.5.** -/
def claim_8_5 : Prop :=
  ∀ (𝒞 𝒜 Ω Ω' : Type) [Fintype 𝒞] [DecidableEq 𝒞] [Fintype 𝒜] [DecidableEq 𝒜]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : ℝ → Ω → 𝒞) (Y : ℝ → Ω' → 𝒞)
    (t t' : ℝ) (π : 𝒞 → 𝒜) (J S S' : 𝒞 → 𝒞 → ℝ),
    LocalTraffic μ X t (fun c d => jpos J c d + S c d) →
    LocalTraffic ν Y t' (fun c d => jpos J c d + S' c d) →
    (∀ c, ν.real {ω | Y t' ω = c} = μ.real {ω | X t ω = c}) →
    let L := pairLaw μ (fun s ω => π (X s ω)) t
    let L' := pairLaw ν (fun s ω => π (Y s ω)) t'
    let Δ := agg π fun c d => S c d - S' c d
    let lim := 1 / 2 * (∑ b, ∑ a ∈ Finset.univ.erase b, |Δ a b| +
      ∑ b, |∑ a ∈ Finset.univ.erase b, Δ a b|)
    Tendsto (fun δ => tvPair (L δ) (L' δ) / δ) (nhdsWithin 0 (Ioi 0)) (nhds lim) ∧
    (lim = 0 ↔ ∀ a b, a ≠ b → agg π S a b = agg π S' a b)

/-- **Corollary 10.4.** -/
def claim_10_4 : Prop :=
  ∀ (𝒞 Ω Ω' : Type) [Fintype 𝒞] [DecidableEq 𝒞] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℝ → Ω → 𝒞) (Y : ℝ → Ω' → 𝒞) (t t' α : ℝ) (J : 𝒞 → 𝒞 → ℝ), 0 ≤ α →
    LocalTraffic μ X t (fun c d => fal α (J c d)) →
    LocalTraffic ν Y t' (fun c d => fal 0 (J c d)) →
    (∀ c, ν.real {ω | Y t' ω = c} = μ.real {ω | X t ω = c}) →
    let lim := α * ∑ d, ∑ c ∈ Finset.univ.erase d, |J c d|
    Tendsto (fun δ => tvPair (pairLaw μ X t δ) (pairLaw ν Y t' δ) / δ)
      (nhdsWithin 0 (Ioi 0)) (nhds lim) ∧
    ((∃ c d, c ≠ d ∧ J c d ≠ 0) → 0 < α → 0 < lim)

end Nightfall.Monograph
