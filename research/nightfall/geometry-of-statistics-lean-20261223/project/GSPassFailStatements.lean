import GSHamiltonianStatements

/-! # A pass/fail test for a phase state: definitions and frozen propositions

For each copy one term of the parent Hamiltonian is picked at random and measured. The term
`(1 - Z^v)/2` has probability `1/(n+r)`, and `1 - Re U_g` has probability `2/(n+r)`, with its
outcome halved. The state passes when every outcome is zero. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The observable measured when a term is picked. Its outcomes lie in `[0,1]`. -/
noncomputable def testEffect (C : Code ι) (ζ : Word ι → ℂ) {m r : ℕ} (P : ParentData C m r) :
    Fin m ⊕ Fin r → Op ι :=
  Sum.elim (fun j => checkTerm (P.v j)) (fun i => (1 / 2 : ℂ) • shiftTerm C ζ (P.g i))

/-- The probability of picking a term, for length `n`. -/
noncomputable def testWeight (n m r : ℕ) : Fin m ⊕ Fin r → ℝ :=
  Sum.elim (fun _ => 1 / ((n : ℝ) + r)) (fun _ => 2 / ((n : ℝ) + r))

end Defs

/-- The test: local observables, `(n + r) log(1/δ) / ε` copies suffice, and the phase state
always passes. `J l` is the term picked for copy `l` and `X l` its outcome; the joint law of
the pair enters through the probability of each pick and the mean of the outcome on it. -/
def claimPassFail : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    ∀ ζ : Word ι → ℂ, (∀ c ∈ C, ‖ζ c‖ = 1) → ∀ (m r : ℕ) (P : ParentData C m r),
      (∀ a, Effect (testEffect C ζ P a) ∧ ∃ A : Finset ι,
        A.card ≤ max (dualOrder C) (spanWeight C) ∧ ActsOn A (testEffect C ζ P a)) ∧
      (∀ a, 0 ≤ testWeight (Fintype.card ι) m r a) ∧
      ∑ a, testWeight (Fintype.card ι) m r a = 1 ∧
      ∀ N : Op ι, density N →
        ∑ a, testWeight (Fintype.card ι) m r a * (expect (testEffect C ζ P a) N).re =
          (expect (parentH C ζ P) N).re / ((Fintype.card ι : ℝ) + r) ∧
        (1 - fidelity C ζ N) / ((Fintype.card ι : ℝ) + r) ≤
          (expect (parentH C ζ P) N).re / ((Fintype.card ι : ℝ) + r) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (L : ℕ)
          (J : Fin L → Ω → Fin m ⊕ Fin r) (X : Fin L → Ω → ℝ),
          (∀ l, AEMeasurable (X l) μ ∧ ∀ᵐ ω ∂μ, X l ω ∈ Set.Icc (0 : ℝ) 1) →
          (∀ l a, MeasurableSet {ω | J l ω = a} ∧
            μ.real {ω | J l ω = a} = testWeight (Fintype.card ι) m r a ∧
            ∫ ω in {ω | J l ω = a}, X l ω ∂μ =
              testWeight (Fintype.card ι) m r a * (expect (testEffect C ζ P a) N).re) →
          ProbabilityTheory.iIndepFun X μ →
          (∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
            ((Fintype.card ι : ℝ) + r) * Real.log (1 / δ) / ε ≤ L →
            fidelity C ζ N < 1 - ε → μ.real {ω | ∀ l, X l ω = 0} ≤ δ) ∧
          (N = phaseMemory C ζ → ∀ᵐ ω ∂μ, ∀ l, X l ω = 0)

end Nightfall.GeometryOfStatistics
