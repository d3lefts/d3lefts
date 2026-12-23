import GSExactStatements

/-! # The classical determination order: definitions and frozen propositions -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Defs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A probability law on a finite type. -/
def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The marginal law on the sites `A`. -/
noncomputable def lawMarginal (A : Finset ι) (p : Word ι → ℝ) : Word A → ℝ := by
  classical
  exact fun a => ∑ x : Word ι, if restrictWord A x = a then p x else 0

/-- Equal marginals on every set of at most `k` sites. -/
def LawAgreement (k : ℕ) (p q : Word ι → ℝ) : Prop :=
  ∀ A : Finset ι, A.card ≤ k → lawMarginal A p = lawMarginal A q

/-- `p` is the only law with its marginals on at most `k` sites. -/
def LawDetermined (k : ℕ) (p : Word ι → ℝ) : Prop :=
  IsLaw p ∧ ∀ q, IsLaw q → LawAgreement k p q → q = p

/-- The uniform law on the code. -/
noncomputable def uniformLaw (C : Code ι) : Word ι → ℝ := by
  classical
  exact fun x => if x ∈ C then ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ else 0

/-- `K_prob(C)`: the determination order of the uniform law among all laws. -/
noncomputable def probOrder (C : Code ι) : ℕ := sInf {k | LawDetermined k (uniformLaw C)}

/-- The covering radius of a code in the full space. -/
noncomputable def covRadius (D : Code ι) : ℕ :=
  sInf {t | ∀ x : Word ι, ∃ v ∈ D, wt (x + v) ≤ t}

/-- Total variation distance. -/
noncomputable def tv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

end Defs

/-- Theorem 13.1, with the sharp statement at every order. -/
def claimClassicalOrder : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι),
    probOrder C = max (dualOrder C) (covRadius (dualCode C)) ∧
    ∀ k, LawDetermined k (uniformLaw C) ↔ max (dualOrder C) (covRadius (dualCode C)) ≤ k

/-- Corollary 13.2. -/
def claimClassicalQuantum : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι), C ≠ ⊥ → Reached C →
    covRadius (dualCode C) ≤ spanWeight C ∧
    worstOrder C = max (probOrder C) (spanWeight C) ∧
    cliffordOrder C = max (probOrder C) (spanWeight C) ∧
    (¬ Carries322 C → worstOrder C = spanWeight C ∧ probOrder C ≤ spanWeight C) ∧
    (Intersecting C → covRadius (dualCode C) ≤ minDist C)

/-- Proposition 13.3. `T` bounds the distance of every marginal on at most `k` sites. -/
def claimClassicalStability : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : Code ι) (k : ℕ), probOrder C ≤ k →
    ∀ (p : Word ι → ℝ) (T : ℝ), IsLaw p →
      (∀ A : Finset ι, A.card ≤ k →
        tv (lawMarginal A p) (lawMarginal A (uniformLaw C)) ≤ T) →
      tv p (uniformLaw C) ≤
        (((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) C) +
          Real.sqrt (2 ^ Module.finrank (ZMod 2) C) *
            (((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) C + 2) / 2)) * T

end Nightfall.GeometryOfStatistics
