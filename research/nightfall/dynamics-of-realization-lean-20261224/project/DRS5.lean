import Mathlib

/-! # Section 5: coherent realization and minimal-current dynamics (definitions and statements) -/

open MeasureTheory Set Filter

namespace Nightfall.Realization

/-! ### C-1 and C-2 -/

section Coherent
variable {𝒞 H : Type} [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **C-1.** A finite resolution of the identity by orthogonal projections. -/
structure Resolution (𝒞 H : Type) [Fintype 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  P : 𝒞 → H →L[ℂ] H
  selfAdj : ∀ c x y, inner ℂ (P c x) y = inner ℂ x (P c y)
  idem : ∀ c x, P c (P c x) = P c x
  orth : ∀ c d, c ≠ d → ∀ x, P c (P d x) = 0
  complete : ∀ x, ∑ c, P c x = x

/-- `p_c = ⟨ψ, P_c ψ⟩`. -/
noncomputable def bornW (R : Resolution 𝒞 H) (ψ : H) (c : 𝒞) : ℝ := (inner ℂ ψ (R.P c ψ)).re

/-- `J_{cd} = (2/ħ) Im ⟨ψ, P_c H P_d ψ⟩`. -/
noncomputable def curr (ħ : ℝ) (R : Resolution 𝒞 H) (Ham : H →L[ℂ] H) (ψ : H) (c d : 𝒞) : ℝ :=
  2 / ħ * (inner ℂ ψ (R.P c (Ham (R.P d ψ)))).im

/-- **C-2.** An absolutely continuous normalized solution of the Schrödinger equation on `[0,T]`
for a measurable family of Hermitian operators with integrable norm. -/
structure IsCoherent (ħ T : ℝ) (Ham : ℝ → H →L[ℂ] H) (ψ : ℝ → H) : Prop where
  hbar : 0 < ħ
  time : 0 < T
  herm : ∀ t x y, inner ℂ (Ham t x) y = inner ℂ x (Ham t y)
  integ : IntervalIntegrable Ham volume 0 T
  ac : AbsolutelyContinuousOnInterval ψ 0 T
  eq : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt ψ (-(Complex.I / ħ) • Ham t (ψ t)) t
  unit : ‖ψ 0‖ = 1

end Coherent

/-- **Lemma 5.1.** -/
def claim_5_1 : Prop :=
  ∀ (𝒞 H : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ħ T : ℝ) (R : Resolution 𝒞 H) (Ham : ℝ → H →L[ℂ] H) (ψ : ℝ → H),
    IsCoherent ħ T Ham ψ →
    (∀ t ∈ Icc 0 T, (∀ c, 0 ≤ bornW R (ψ t) c) ∧ ∑ c, bornW R (ψ t) c = 1 ∧
      (∀ c d, curr ħ R (Ham t) (ψ t) c d = -curr ħ R (Ham t) (ψ t) d c) ∧
      ∀ c, curr ħ R (Ham t) (ψ t) c c = 0) ∧
    (∀ᵐ t, t ∈ Ioo 0 T → ∀ c, HasDerivAt (fun s => bornW R (ψ s) c)
      (∑ d ∈ Finset.univ.erase c, curr ħ R (Ham t) (ψ t) c d) t) ∧
    (ContinuousOn Ham (Icc 0 T) → ∀ t ∈ Icc 0 T, ∀ c,
      HasDerivWithinAt (fun s => bornW R (ψ s) c)
        (∑ d ∈ Finset.univ.erase c, curr ħ R (Ham t) (ψ t) c d) (Icc 0 T) t)

/-! ### C-3 and C-4 -/

section Process
variable {𝒞 Ω : Type} [Fintype 𝒞] [DecidableEq 𝒞]

/-- **C-3.** Elementary non-counterflow with the net current `J`. -/
def NonCounterflow (J F : 𝒞 → 𝒞 → ℝ) : Prop :=
  (∀ c d, 0 ≤ F c d) ∧ (∀ c, F c c = 0) ∧
    ∀ c d, c ≠ d → F c d - F d c = J c d ∧ F c d * F d c = 0

/-- `q_{c←d}(t) = F_{cd}(t)/p_d(t)`, and `0` where `p_d(t) = 0`. -/
noncomputable def rateOf (F : 𝒞 → 𝒞 → ℝ → ℝ) (p : 𝒞 → ℝ → ℝ) (c d : 𝒞) (t : ℝ) : ℝ :=
  if 0 < p d t then F c d t / p d t else 0

/-- The right side of the forward master equation. -/
def inflow (q : 𝒞 → 𝒞 → ℝ → ℝ) (ν : 𝒞 → ℝ → ℝ) (c : 𝒞) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.univ.erase c, (q c d t * ν d t - q d c t * ν c t)

/-- An absolutely continuous solution of the forward master equation on `[0,T]`. -/
def IsForward (T : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ) (ν : 𝒞 → ℝ → ℝ) : Prop :=
  ∀ c, AbsolutelyContinuousOnInterval (ν c) 0 T ∧
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (ν c) (inflow q ν c t) t

/-- Uniqueness of the forward master equation from the initial vector `ν₀`. -/
def ForwardUnique (T : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ) (ν₀ : 𝒞 → ℝ) : Prop :=
  ∀ ν ν', IsForward T q ν → IsForward T q ν' → (∀ c, ν c 0 = ν₀ c) → (∀ c, ν' c 0 = ν₀ c) →
    ∀ t ∈ Icc 0 T, ∀ c, ν c t = ν' c t

/-- The generator `(L_t f)(d) = ∑_{c ≠ d} q_{c←d}(t) (f(c) - f(d))`. -/
def gen (q : 𝒞 → 𝒞 → ℝ → ℝ) (t : ℝ) (f : 𝒞 → ℝ) (d : 𝒞) : ℝ :=
  ∑ c ∈ Finset.univ.erase d, q c d t * (f c - f d)

/-- The realized past `𝔉_s = σ(X_r : 0 ≤ r ≤ s)`. -/
def past (X : ℝ → Ω → 𝒞) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ r ∈ Icc 0 s, MeasurableSpace.comap (X r) ⊤

/-- A nonexplosive right-continuous jump process on `[0,T]` with rates `q`: right-continuous paths
with left limits in the finite label set, integrable jump activity, and the martingale problem for
the generator with respect to the realized past. -/
structure JumpProcess [MeasurableSpace Ω] (T : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ) (μ : Measure Ω)
    (X : ℝ → Ω → 𝒞) : Prop where
  meas : ∀ t c, MeasurableSet {ω | X t ω = c}
  rcont : ∀ ω, ∀ t ∈ Ico 0 T, ∀ᶠ s in nhdsWithin t (Ioi t), X s ω = X t ω
  llim : ∀ ω, ∀ t ∈ Ioc 0 T, ∃ c, ∀ᶠ s in nhdsWithin t (Iio t), X s ω = c
  activity : ∀ c d, c ≠ d → Integrable
    (fun z : ℝ × Ω => q c d z.1 * if X z.1 z.2 = d then 1 else 0)
    ((volume.restrict (Ioc 0 T)).prod μ)
  mart : ∀ (f : 𝒞 → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[past X s] A →
    ∫ ω in A, (f (X t ω) - f (X s ω)) ∂μ = ∫ ω in A, (∫ r in s..t, gen q r f (X r ω)) ∂μ

end Process

/-- A nonnegative current-matching representative, zero at zero-weight labels. -/
def Represents {𝒞 : Type} (J F : 𝒞 → 𝒞 → ℝ) (p : 𝒞 → ℝ) : Prop :=
  (∀ c d, 0 ≤ F c d) ∧ (∀ c, F c c = 0) ∧ (∀ c d, c ≠ d → F c d - F d c = J c d) ∧
    ∀ c d, p c = 0 ∨ p d = 0 → F c d = 0

/-- **C-1 to C-4** on one time interval: a coherent state with its Born weights and currents, a
fine current-matching traffic that vanishes at zero-weight labels, a jump process with the resulting rates and the
Born initial law, and uniqueness of the forward equation from that law. -/
structure Model (𝒞 H Ω : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] where
  ħ : ℝ
  T : ℝ
  R : Resolution 𝒞 H
  Ham : ℝ → H →L[ℂ] H
  ψ : ℝ → H
  coh : IsCoherent ħ T Ham ψ
  F : 𝒞 → 𝒞 → ℝ → ℝ
  traffic : ∀ t ∈ Icc 0 T,
    Represents (curr ħ R (Ham t) (ψ t)) (fun c d => F c d t) (bornW R (ψ t))
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  X : ℝ → Ω → 𝒞
  jump : JumpProcess T (rateOf F fun c t => bornW R (ψ t) c) μ X
  init : ∀ c, μ.real {ω | X 0 ω = c} = bornW R (ψ 0) c
  regular : ForwardUnique T (rateOf F fun c t => bornW R (ψ t) c) (bornW R (ψ 0))

/-- Classical existence theorem, used as a named hypothesis: on a finite label set, bounded
measurable rates and an initial law admit a jump process solving the martingale problem
(Ethier and Kurtz 1986, Chapter 4; Kallenberg 2002, Chapter 12). -/
def JumpExistence : Prop :=
  ∀ (𝒞 : Type) [Fintype 𝒞] [DecidableEq 𝒞] (T K : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ) (ν₀ : 𝒞 → ℝ), 0 < T →
    (∀ c d, c ≠ d → Measurable (q c d) ∧ ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K) →
    (∀ c, 0 ≤ ν₀ c) → ∑ c, ν₀ c = 1 →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → 𝒞), JumpProcess T q μ X ∧ ∀ c, μ.real {ω | X 0 ω = c} = ν₀ c

/-- **Lemma 5.3.** Existence and uniqueness for the forward equation, and uniqueness in law for
the martingale problem, are proved. Existence of the process rests on `JumpExistence`. -/
def claim_5_3 : Prop :=
  ∀ (𝒞 : Type) [Fintype 𝒞] [DecidableEq 𝒞] (T K : ℝ) (q : 𝒞 → 𝒞 → ℝ → ℝ), 0 < T →
    (∀ c d, c ≠ d → Measurable (q c d) ∧ ∀ t ∈ Icc 0 T, 0 ≤ q c d t ∧ q c d t ≤ K) →
    ∀ ν₀ : 𝒞 → ℝ, (∀ c, 0 ≤ ν₀ c) → ∑ c, ν₀ c = 1 →
      (∃ ν, IsForward T q ν ∧ (∀ c, ν c 0 = ν₀ c) ∧
        ∀ t ∈ Icc 0 T, (∀ c, 0 ≤ ν c t) ∧ ∑ c, ν c t = 1) ∧
      ForwardUnique T q ν₀ ∧
      (∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (X : ℝ → Ω → 𝒞) (X' : ℝ → Ω' → 𝒞),
        JumpProcess T q μ X → JumpProcess T q μ' X' → (∀ c, μ.real {ω | X 0 ω = c} = ν₀ c) →
        (∀ c, μ'.real {ω | X' 0 ω = c} = ν₀ c) →
        ∀ (I : Finset ℝ) (B : ℝ → Set 𝒞), (∀ r ∈ I, r ∈ Icc 0 T) →
          μ.real {ω | ∀ r ∈ I, X r ω ∈ B r} = μ'.real {ω | ∀ r ∈ I, X' r ω ∈ B r}) ∧
      (JumpExistence → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : ℝ → Ω → 𝒞),
          JumpProcess T q μ X ∧ ∀ c, μ.real {ω | X 0 ω = c} = ν₀ c)

/-- **Theorem 5.4.** -/
def claim_5_4 : Prop :=
  ∀ (𝒞 H Ω : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω),
    ∀ t ∈ Icc 0 M.T, ∀ c, M.μ.real {ω | M.X t ω = c} = bornW M.R (M.ψ t) c

/-- Rates of the three-cell cycle `0 → 1 → 2 → 0`. -/
def cycRate (b : ℝ) (c d : Fin 3) (_ : ℝ) : ℝ := if c = d + 1 then b else 0

/-- **Proposition 5.5**, formulas (5.1) and (5.2), and an example in which the coarse record process
is not Markov. -/
def claim_5_5 : Prop :=
  (∀ (𝒞 H Ω : Type) [Fintype 𝒞] [DecidableEq 𝒞] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [MeasurableSpace Ω] (M : Model 𝒞 H Ω), ∀ t ∈ Icc 0 M.T,
    (∀ (I : Finset ℝ) (B : ℝ → Set 𝒞), (∀ r ∈ I, r ∈ Icc t M.T) →
      let E : Set Ω := {ω | ∀ r ∈ I, M.X r ω ∈ B r}
      M.μ[E.indicator (fun _ => (1 : ℝ)) | past M.X t] =ᵐ[M.μ] fun ω =>
        M.μ.real (E ∩ {ω' | M.X t ω' = M.X t ω}) / M.μ.real {ω' | M.X t ω' = M.X t ω}) ∧
    ∀ (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (π : 𝒞 → 𝒜) (a : 𝒜),
      let qA : ℝ := ∑ d ∈ Finset.univ.filter fun d => π d = a, bornW M.R (M.ψ t) d
      0 < qA →
      M.μ.real {ω | π (M.X t ω) = a} = qA ∧
      (∀ d, M.μ.real {ω | M.X t ω = d ∧ π (M.X t ω) = a} / M.μ.real {ω | π (M.X t ω) = a} =
        if π d = a then bornW M.R (M.ψ t) d / qA else 0) ∧
      ∀ E : Set Ω, MeasurableSet E →
        M.μ.real (E ∩ {ω | π (M.X t ω) = a}) / M.μ.real {ω | π (M.X t ω) = a} =
          ∑ d ∈ Finset.univ.filter fun d => π d = a, bornW M.R (M.ψ t) d / qA *
            (M.μ.real (E ∩ {ω | M.X t ω = d}) / M.μ.real {ω | M.X t ω = d})) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T b : ℝ)
    (X : ℝ → Ω → Fin 3), 0 < T → 0 < b → JumpProcess T (cycRate b) μ X →
    (∀ c, μ.real {ω | X 0 ω = c} = 1 / 3) →
    let Y : ℝ → Ω → Bool := fun t ω => decide (X t ω = 2)
    ¬ ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u → u ≤ T → ∀ x y z,
      μ.real {ω | Y s ω = x ∧ Y t ω = y ∧ Y u ω = z} * μ.real {ω | Y t ω = y} =
        μ.real {ω | Y s ω = x ∧ Y t ω = y} * μ.real {ω | Y t ω = y ∧ Y u ω = z})

end Nightfall.Realization
