import GSExactStatements

/-! # Parent Hamiltonian, stability and recovery: definitions and frozen propositions -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `E` on the sites `A`, tensored with the identity off `A`. -/
noncomputable def lift (A : Finset ι) (E : Op A) : Op ι := by
  classical
  exact fun x y => if outsideEq A x y then E (restrictWord A x) (restrictWord A y) else 0

/-- `M` acts only on the sites `A`. -/
def ActsOn (A : Finset ι) (M : Op ι) : Prop := ∃ E : Op A, M = lift A E

/-- `ζ(c+g) conj ζ(c)` for the word `c` singled out by `P`, and `1` if there is none. -/
noncomputable def phaseOf (ζ : Word ι → ℂ) (g : Word ι) (P : Word ι → Prop) : ℂ := by
  classical
  exact if h : ∃ c, P c then ζ (h.choose + g) * star (ζ h.choose) else 1

/-- The diagonal of `Δ_g`: it looks at `x` on the support of `g` only. -/
noncomputable def shiftPhase (C : Code ι) (ζ : Word ι → ℂ) (g x : Word ι) : ℂ :=
  phaseOf ζ g (fun c => c ∈ C ∧ ∀ i, g i ≠ 0 → c i = x i)

/-- A shift by `g` after a diagonal phase. -/
noncomputable def phShift (g : Word ι) (Δ : Word ι → ℂ) : Op ι :=
  fun y x => if y = x + g then Δ x else 0

/-- The twisted shift `U_g = X^g Δ_g` (Definition 11.1). -/
noncomputable def twistedShift (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) : Op ι :=
  phShift g (shiftPhase C ζ g)

/-- The check `Z^v`. -/
noncomputable def checkOp (v : Word ι) : Op ι := fun x y => if x = y then signChar v x else 0

/-- `Re U = (U + U*)/2`. -/
noncomputable def rePart (U : Op ι) : Op ι := fun x y => (U x y + star (U y x)) / 2

/-- The bases of low weight used in Part 3. -/
structure ParentData (C : Code ι) (m r : ℕ) where
  v : Fin m → Word ι
  g : Fin r → Word ι
  v_low : ∀ j, v j ∈ dualCode C ∧ wt (v j) ≤ dualOrder C
  v_indep : LinearIndependent (ZMod 2) v
  v_span : Submodule.span (ZMod 2) (Set.range v) = dualCode C
  g_low : ∀ i, g i ∈ C ∧ wt (g i) ≤ spanWeight C ∧ Meets C (g i)
  g_indep : LinearIndependent (ZMod 2) g
  g_span : Submodule.span (ZMod 2) (Set.range g) = C

/-- The term `(1 - Z^v)/2`. -/
noncomputable def checkTerm (v : Word ι) : Op ι := (1 / 2 : ℂ) • (1 - checkOp v)

/-- The term `1 - Re U_g`. -/
noncomputable def shiftTerm (C : Code ι) (ζ : Word ι → ℂ) (g : Word ι) : Op ι :=
  1 - rePart (twistedShift C ζ g)

/-- The parent Hamiltonian (Definition 11.3). -/
noncomputable def parentH (C : Code ι) (ζ : Word ι → ℂ) {m r : ℕ} (P : ParentData C m r) :
    Op ι :=
  ∑ j, checkTerm (P.v j) + ∑ i, shiftTerm C ζ (P.g i)

/-- `Tr(MN)`. -/
noncomputable def expect (M N : Op ι) : ℂ := ∑ x : Word ι, ∑ y : Word ι, M x y * N y x

/-- `⟨ψ_ζ|N|ψ_ζ⟩`. -/
noncomputable def fidelity (C : Code ι) (ζ : Word ι → ℂ) (N : Op ι) : ℝ :=
  (expect N (phaseMemory C ζ)).re

/-- A two-outcome measurement: `0 ≤ E ≤ 1`. -/
def Effect (E : Op ι) : Prop := psd E ∧ psd (1 - E)

/-- Trace distance as the best advantage of one measurement. `claimTraceDistance` identifies
it with half the sum of the absolute eigenvalues of the difference. -/
noncomputable def traceDist (M N : Op ι) : ℝ :=
  sSup {t | ∃ E : Op ι, Effect E ∧ t = (expect E (M - N)).re}

/-- `T_k`: the largest trace distance of the marginals on at most `k` sites. -/
noncomputable def localDist (k : ℕ) (M N : Op ι) : ℝ :=
  sSup {t | ∃ A : Finset ι, A.card ≤ k ∧ t = traceDist (marginal A M) (marginal A N)}

/-- A pure state given by a vector. -/
def pureOp (a : Word ι → ℂ) : Op ι := fun x y => a x * star (a y)

end Defs

/-- The variational trace distance is half the trace norm. -/
def claimTraceDistance : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M N : Op ι), density M → density N →
    ∀ h : (M - N).IsHermitian, traceDist M N = (∑ i, |h.eigenvalues i|) / 2

/-- Proposition 11.2. -/
def claimLocalSymmetries : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (ζ : Word ι → ℂ),
    (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ g ∈ C, Meets C g →
      (∀ c ∈ C, ∀ y, twistedShift C ζ g y c =
        if y = c + g then ζ (c + g) * star (ζ c) else 0) ∧
      twistedShift C ζ g * (twistedShift C ζ g).conjTranspose = 1 ∧
      (twistedShift C ζ g).conjTranspose * twistedShift C ζ g = 1 ∧
      ActsOn (diffSites g 0) (twistedShift C ζ g) ∧
      (twistedShift C ζ g).mulVec (phaseAmplitude C ζ) = phaseAmplitude C ζ ∧
      (∀ v ∈ dualCode C, (checkOp v).mulVec (phaseAmplitude C ζ) = phaseAmplitude C ζ ∧
        checkOp v * twistedShift C ζ g = twistedShift C ζ g * checkOp v) ∧
      (∀ x ∈ C, ∀ y ∈ C, twistedShift C ζ g y x =
        ζ y * (if y = x + g then 1 else 0) * star (ζ x))

/-- Theorem 11.4, with the facts stated after Definition 11.3. -/
def claimParentGap : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    (∃ m r, m + r = Fintype.card ι ∧ r = Module.finrank (ZMod 2) C ∧
      Nonempty (ParentData C m r)) ∧
    ∀ (ζ : Word ι → ℂ), (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ (m r : ℕ) (P : ParentData C m r),
      m + r = Fintype.card ι ∧
      (∀ j, psd (checkTerm (P.v j)) ∧ ∃ A : Finset ι,
        A.card ≤ max (dualOrder C) (spanWeight C) ∧ ActsOn A (checkTerm (P.v j))) ∧
      (∀ i, psd (shiftTerm C ζ (P.g i)) ∧ ∃ A : Finset ι,
        A.card ≤ max (dualOrder C) (spanWeight C) ∧ ActsOn A (shiftTerm C ζ (P.g i))) ∧
      (parentH C ζ P).mulVec (phaseAmplitude C ζ) = 0 ∧
      psd (parentH C ζ P - (1 - phaseMemory C ζ)) ∧
      ∀ (E : ℝ) (φ : Word ι → ℂ), φ ≠ 0 →
        (parentH C ζ P).mulVec φ = (E : ℂ) • φ →
          (E = 0 ∧ ∃ c : ℂ, φ = c • phaseAmplitude C ζ) ∨ 1 ≤ E

/-- Theorem 12.1. -/
def claimStable : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ k, max (dualOrder C) (spanWeight C) ≤ k →
      ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ N : Op ι, density N →
        1 - fidelity C ζ N ≤ ((Fintype.card ι : ℝ) + Module.finrank (ZMod 2) C) *
          localDist k N (phaseMemory C ζ) ∧
        traceDist N (phaseMemory C ζ) ≤ Real.sqrt
          (((Fintype.card ι : ℝ) + Module.finrank (ZMod 2) C) *
            localDist k N (phaseMemory C ζ))

/-- Theorem 12.2. Part (1) holds for every code; on `[3,2,2]` the threshold is 3 and the
orthogonal competitor below it is a pure state. -/
def claimThreshold : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) →
      (∀ k < spanWeight C, ∃ ζ' : Word ι → ℂ, (∀ c ∈ C, ‖ζ' c‖ = 1) ∧
        expect (phaseMemory C ζ) (phaseMemory C ζ') = 0 ∧
        marginalAgreement k (phaseMemory C ζ) (phaseMemory C ζ') ∧
        localDist k (phaseMemory C ζ') (phaseMemory C ζ) = 0) ∧
      (∀ k, (¬ Carries322 C → spanWeight C ≤ k) → (Carries322 C → 3 ≤ k) →
        ∀ N : Op ι, density N →
        localDist k N (phaseMemory C ζ) ≤ traceDist N (phaseMemory C ζ) ∧
        traceDist N (phaseMemory C ζ) ≤ Real.sqrt
          (((Fintype.card ι : ℝ) + Module.finrank (ZMod 2) C) *
            localDist k N (phaseMemory C ζ))) ∧
      (Carries322 C → ∃ a : Word ι → ℂ, density (pureOp a) ∧
        expect (phaseMemory C ζ) (pureOp a) = 0 ∧
        marginalAgreement 2 (phaseMemory C ζ) (pureOp a) ∧
        localDist 2 (pureOp a) (phaseMemory C ζ) = 0)

/-- The mean of the `L` outcomes. -/
noncomputable def sampleMean {Ω : Type*} {L : ℕ} (X : Fin L → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ l, X l ω) / L

/-- The energy estimate `∑ (1 - z_j)/2 + ∑ (1 - u_i)` from the sample means. -/
noncomputable def energyEstimate {Ω : Type*} {L m r : ℕ} (Z : Fin m → Fin L → Ω → ℝ)
    (U : Fin r → Fin L → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, (1 - sampleMean (Z j) ω) / 2 + ∑ i, (1 - sampleMean (U i) ω)

/-- Corollary 12.3. The outcomes are any `[-1,1]`-valued random variables with the means
of the quantum observables, independent over the copies of each observable. -/
def claimCertify : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ (m r : ℕ) (P : ParentData C m r),
      (∀ j, psd (1 - checkOp (P.v j)) ∧ psd (1 + checkOp (P.v j)) ∧ ∃ A : Finset ι,
        A.card ≤ max (dualOrder C) (spanWeight C) ∧ ActsOn A (checkOp (P.v j))) ∧
      (∀ i, psd (1 - rePart (twistedShift C ζ (P.g i))) ∧
        psd (1 + rePart (twistedShift C ζ (P.g i))) ∧ ∃ A : Finset ι,
        A.card ≤ max (dualOrder C) (spanWeight C) ∧
          ActsOn A (rePart (twistedShift C ζ (P.g i)))) ∧
      ∀ N : Op ι, density N →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (L : ℕ)
        (Z : Fin m → Fin L → Ω → ℝ) (U : Fin r → Fin L → Ω → ℝ),
        (∀ j l, AEMeasurable (Z j l) μ ∧ (∀ᵐ ω ∂μ, Z j l ω ∈ Set.Icc (-1 : ℝ) 1) ∧
          ∫ ω, Z j l ω ∂μ = (expect (checkOp (P.v j)) N).re) →
        (∀ i l, AEMeasurable (U i l) μ ∧ (∀ᵐ ω ∂μ, U i l ω ∈ Set.Icc (-1 : ℝ) 1) ∧
          ∫ ω, U i l ω ∂μ = (expect (rePart (twistedShift C ζ (P.g i))) N).re) →
        (∀ j, ProbabilityTheory.iIndepFun (Z j) μ) →
        (∀ i, ProbabilityTheory.iIndepFun (U i) μ) →
        (∀ η δ : ℝ, 0 < η → 0 < δ → δ < 1 →
          2 * Real.log (2 * Fintype.card ι / δ) / η ^ 2 ≤ L →
          1 - δ ≤ μ.real {ω | 1 - energyEstimate Z U ω -
            ((Fintype.card ι : ℝ) + r) / 2 * η ≤ fidelity C ζ N}) ∧
        (N = phaseMemory C ζ → 0 < L → ∀ᵐ ω ∂μ, energyEstimate Z U ω = 0)

/-- Proposition 12.4. -/
def claimRecovery : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (ζ : Word ι → ℂ),
    (∀ c ∈ C, ‖ζ c‖ = 1) →
      (∀ g ∈ C, Meets C g → ∀ c ∈ C,
        ζ (c + g) * star (ζ c) = 2 ^ Module.finrank (ZMod 2) C *
          star (marginal (diffSites g 0) (phaseMemory C ζ)
            (restrictWord (diffSites g 0) c) (restrictWord (diffSites g 0) (c + g)))) ∧
      ∀ (m r : ℕ) (P : ParentData C m r) (ζ' : Word ι → ℂ), (∀ c ∈ C, ‖ζ' c‖ = 1) →
        (∀ i, marginal (diffSites (P.g i) 0) (phaseMemory C ζ) =
          marginal (diffSites (P.g i) 0) (phaseMemory C ζ')) →
        ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ c ∈ C, ζ' c = θ * ζ c

end Nightfall.GeometryOfStatistics
