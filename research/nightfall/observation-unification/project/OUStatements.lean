import Mathlib

/-!
# Observation-complexity unification: statement layer (DRAFT v0.1, NOT FROZEN)

Status: every declaration below is a definition or a `Prop`. No `theorem` and no `sorry`
appear in this file, and nothing here is proved or certified. The file only fixes the
vocabulary and the exact propositions that later proof modules must discharge. It is awaiting
author sign-off before it is frozen (repository rule: freeze `Statements` before proofs).

Mathematical companion: `../STATEMENT.md` (same numbering).

Adapter obligations to existing certified objects (NOT proved here):
* `InteractionDegreeLE f d` ↔ `Nightfall.ProductSpace.RowBound.HasProdDegreeLE f d`.
* `wynerCI` ↔ `Nightfall.Route1Polylog.wynerCI` (same finite-mixture value set, written with
  `Σ w P log (P/ν)` instead of entropy differences).
* `QTree ι α ℝ` ↔ `Nightfall.ProductSpace.Simulation.DTree ι α` (forgetting the `bad` flag).
* `WynerMSEBound A` from `route1_wyner_general` via `mse ≤ ε² + Pr[|f - t| > ε]` after clipping
  the tree output to `[0,1]` (clipping does not change query counts).
-/

namespace Nightfall.Unification

open Finset

/-! ## Decision trees with arbitrary leaf labels -/

/-- Deterministic adaptive decision trees over words `ι → α` with leaf labels in `γ`. -/
inductive QTree (ι α γ : Type) where
  | leaf (v : γ)
  | node (j : ι) (t : α → QTree ι α γ)

namespace QTree

variable {ι α γ : Type}

/-- Output of the tree on input `x`. -/
def eval : QTree ι α γ → (ι → α) → γ
  | leaf v, _ => v
  | node j t, x => eval (t (x j)) x

/-- Number of coordinate queries made on input `x`. -/
def queries : QTree ι α γ → (ι → α) → ℕ
  | leaf _, _ => 0
  | node j t, x => queries (t (x j)) x + 1

end QTree

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-! ## §1 Sources, tasks and observation complexity -/

/-- `ν` is a probability mass function on words. Arbitrary correlations are allowed. -/
def IsLaw (ν : (ι → α) → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1

/-- Expectation of `g` under the (not necessarily normalized) weight `ν`. -/
def expect (ν g : (ι → α) → ℝ) : ℝ :=
  ∑ x, ν x * g x

/-- `g` reads only the coordinates in `S`. -/
def DependsOn (g : (ι → α) → ℝ) (S : Finset ι) : Prop :=
  ∀ x y : ι → α, (∀ i ∈ S, x i = y i) → g x = g y

/-- Law-free interaction degree: `f` is a sum of terms each reading at most `d` coordinates.
A `T`-query quantum acceptance probability has interaction degree at most `2T`. -/
def InteractionDegreeLE (f : (ι → α) → ℝ) (d : ℕ) : Prop :=
  ∃ g : Finset ι → (ι → α) → ℝ,
    (∀ S, DependsOn (g S) S) ∧ (∀ S, d < S.card → g S = 0) ∧ ∀ x, f x = ∑ S, g S x

/-- Mean-square error of the tree `t` for the target `f` under `ν`. -/
def mse (ν f : (ι → α) → ℝ) (t : QTree ι α ℝ) : ℝ :=
  expect ν (fun x => (f x - t.eval x) ^ 2)

/-- Worst-case budget `n` suffices: every `[0,1]`-valued target of interaction degree `≤ d`
has a tree of depth `≤ n` with mean-square error `≤ τ` under `ν`. The tree may depend on `f`. -/
def BudgetSuffices (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ) (n : ℕ) : Prop :=
  ∀ f : (ι → α) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → InteractionDegreeLE f d →
    ∃ t : QTree ι α ℝ, (∀ x, t.queries x ≤ n) ∧ mse ν f t ≤ τ

/-- **Observation complexity** `Obs_d(ν, τ)`. -/
noncomputable def obs (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ) : ℕ :=
  sInf {n | BudgetSuffices ν d τ n}

/-- Well-definedness obligation: querying every coordinate always suffices. -/
def ObsWellDefined : Prop :=
  ∀ (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ), IsLaw ν → 0 ≤ τ →
    BudgetSuffices ν d τ (Fintype.card ι)

/-! ## Marginals, Wyner common information and shadows -/

/-- `ν` and `ν'` have the same marginals on every set of at most `k` coordinates. -/
def MarginalsAgree (k : ℕ) (ν ν' : (ι → α) → ℝ) : Prop :=
  ∀ (S : Finset ι) (g : (ι → α) → ℝ), S.card ≤ k → DependsOn g S → expect ν g = expect ν' g

/-- Mass of a product law at a word. -/
def prodMass (P : ι → α → ℝ) (x : ι → α) : ℝ :=
  ∏ i, P i (x i)

/-- `I(Θ; X)` for the finite product-mixture decomposition `ν = Σ_θ w_θ ⊗_i P_θ,i`. -/
noncomputable def mixtureInfo {k : ℕ} (w : Fin k → ℝ) (P : Fin k → ι → α → ℝ)
    (ν : (ι → α) → ℝ) : ℝ :=
  ∑ θ, w θ * ∑ x, prodMass (P θ) x * Real.log (prodMass (P θ) x / ν x)

/-- Values of `I(Θ; X)` over all finite product-mixture decompositions of `ν`. -/
def wynerValues (ν : (ι → α) → ℝ) : Set ℝ :=
  {s | ∃ (k : ℕ) (w : Fin k → ℝ) (P : Fin k → ι → α → ℝ),
    (∀ θ, 0 ≤ w θ) ∧ ∑ θ, w θ = 1 ∧ (∀ θ i a, 0 ≤ P θ i a) ∧ (∀ θ i, ∑ a, P θ i a = 1) ∧
    (∀ x, ν x = ∑ θ, w θ * prodMass (P θ) x) ∧ s = mixtureInfo w P ν}

/-- Wyner common information (finite-mixture form, natural logarithm). -/
noncomputable def wynerCI (ν : (ι → α) → ℝ) : ℝ :=
  sInf (wynerValues ν)

/-- **Shadow common information** of order `k`: the least common information of any law that
agrees with `ν` on all marginals of order at most `k`. Nonincreasing as `k` decreases and at
most `wynerCI ν`. -/
noncomputable def shadowCI (k : ℕ) (ν : (ι → α) → ℝ) : ℝ :=
  sInf {s | ∃ ν' : (ι → α) → ℝ, IsLaw ν' ∧ MarginalsAgree k ν ν' ∧ s = wynerCI ν'}

/-! ## Query-local latent representations (exact form of the Wyner paper) -/

/-- An exact query-local representation of `ν` with locality `b` and recovery depth `r`. -/
structure QueryLocalRep (ν : (ι → α) → ℝ) (Λ β : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype β] [DecidableEq β] (b r : ℕ) where
  /-- Latent law. -/
  μ : (Λ → β) → ℝ
  law : IsLaw μ
  /-- Observation map. -/
  Φ : (Λ → β) → (ι → α)
  pushforward : ∀ x, ν x = ∑ z ∈ univ.filter (fun z => Φ z = x), μ z
  /-- Each observed coordinate reads at most `b` latent coordinates. -/
  localRead : ∀ i, ∃ S : Finset Λ, S.card ≤ b ∧
    ∀ z z' : Λ → β, (∀ l ∈ S, z l = z' l) → Φ z i = Φ z' i
  /-- Each latent coordinate is recovered on the latent support by `≤ r` observed queries. -/
  recover : ∀ l, ∃ T : QTree ι α β, (∀ x, T.queries x ≤ r) ∧
    ∀ z, 0 < μ z → T.eval (Φ z) = z l

/-! ## Conditioning on one coordinate -/

/-- `ν(x_j = a)`. -/
def mass (ν : (ι → α) → ℝ) (j : ι) (a : α) : ℝ :=
  ∑ x ∈ univ.filter (fun x : ι → α => x j = a), ν x

/-- The conditional law `ν(· | x_j = a)`. -/
noncomputable def cond (ν : (ι → α) → ℝ) (j : ι) (a : α) : (ι → α) → ℝ :=
  fun x => if x j = a then ν x / mass ν j a else 0

/-! ## §2 Statements that are proposed as theorems (proof obligations) -/

/-- **Theorem A (marginal locality).** The error of a depth-`≤ n` tree on a degree-`≤ d` target
depends on the source only through its marginals of order `≤ 2d + n`. -/
def MarginalLocality : Prop :=
  ∀ (ν ν' f : (ι → α) → ℝ) (d n : ℕ) (t : QTree ι α ℝ),
    MarginalsAgree (2 * d + n) ν ν' → InteractionDegreeLE f d →
      (∀ x, t.queries x ≤ n) → mse ν f t = mse ν' f t

/-- **Corollary A′.** Whether budget `n` suffices depends only on marginals of order `≤ 2d + n`. -/
def BudgetMarginalInvariance : Prop :=
  ∀ (ν ν' : (ι → α) → ℝ) (d n : ℕ) (τ : ℝ),
    MarginalsAgree (2 * d + n) ν ν' → (BudgetSuffices ν d τ n ↔ BudgetSuffices ν' d τ n)

/-- Imported input (mean-square form of the certified `route1_wyner_general`), with budget
function `A`. -/
def WynerMSEBound (A : ℕ → ℝ → ℝ) : Prop :=
  ∀ (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ), IsLaw ν → 1 ≤ d → 0 < τ →
    ∀ n : ℕ, A d τ * (1 + wynerCI ν) < n → BudgetSuffices ν d τ n

/-- **Theorem B (shadow–Wyner bound).** Any law sharing the marginals of order `≤ 2d + n` may
stand in for `ν` in the Wyner bound. -/
def ShadowWynerBound (A : ℕ → ℝ → ℝ) : Prop :=
  ∀ (ν ν' : (ι → α) → ℝ) (d n : ℕ) (τ : ℝ), IsLaw ν' → 1 ≤ d → 0 < τ →
    MarginalsAgree (2 * d + n) ν ν' → A d τ * (1 + wynerCI ν') < n → BudgetSuffices ν d τ n

/-- Theorem B follows from Theorem A and the imported Wyner bound. -/
def ShadowWynerFromParts (A : ℕ → ℝ → ℝ) : Prop :=
  MarginalLocality (ι := ι) (α := α) → WynerMSEBound (ι := ι) (α := α) A →
    ShadowWynerBound (ι := ι) (α := α) A

/-- **Proposition R (representation transfer).** A latent budget `n` at degree `b·d` gives an
observed budget `r·n` at degree `d`. -/
def RepresentationTransfer : Prop :=
  ∀ (Λ β : Type) [Fintype Λ] [DecidableEq Λ] [Fintype β] [DecidableEq β]
    (ν : (ι → α) → ℝ) (b r d n : ℕ) (τ : ℝ) (R : QueryLocalRep ν Λ β b r),
    BudgetSuffices R.μ (b * d) τ n → BudgetSuffices ν d τ (r * n)

/-- **Proposition S (restriction).** Query `x_j` first, then use per-branch budgets whose
mass-weighted tolerances sum to at most `τ`. -/
def RestrictionRule : Prop :=
  ∀ (ν : (ι → α) → ℝ) (d n : ℕ) (τ : ℝ) (j : ι) (τa : α → ℝ), IsLaw ν →
    (∀ a, 0 ≤ τa a) → ∑ a, mass ν j a * τa a ≤ τ →
    (∀ a, 0 < mass ν j a → BudgetSuffices (cond ν j a) d (τa a) n) →
    BudgetSuffices ν d τ (n + 1)

/-! ## §3 Certificate calculus and the unification conjecture -/

/-- Source-only certificates at fixed coordinate and alphabet types, with Wyner budget `A`.
A certificate never looks at the target `f`. -/
inductive Cert (A : ℕ → ℝ → ℝ) : ((ι → α) → ℝ) → ℕ → ℝ → ℕ → Prop
  /-- Shadow–Wyner leaf rule (Theorem B). -/
  | shadowWyner {ν ν' : (ι → α) → ℝ} {d n : ℕ} {τ : ℝ} :
      IsLaw ν' → MarginalsAgree (2 * d + n) ν ν' → A d τ * (1 + wynerCI ν') < n →
      Cert A ν d τ n
  /-- Adaptive restriction rule (Proposition S). -/
  | restrict {ν : (ι → α) → ℝ} {d n : ℕ} {τ : ℝ} (j : ι) (τa : α → ℝ) :
      (∀ a, 0 ≤ τa a) → ∑ a, mass ν j a * τa a ≤ τ →
      (∀ a, 0 < mass ν j a → Cert A (cond ν j a) d (τa a) n) →
      Cert A ν d τ (n + 1)

/-- Certified budget: one latent representation (Proposition R) followed by a certificate for the
latent law. The identity representation (`b = r = 1`) is always available. -/
def CertBudget (A : ℕ → ℝ → ℝ) (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ) (N : ℕ) : Prop :=
  ∃ (Λ β : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Fintype β) (_ : DecidableEq β)
    (b r n : ℕ) (R : QueryLocalRep ν Λ β b r),
    Cert A R.μ (b * d) τ n ∧ r * n ≤ N

/-- **Soundness obligation.** Certified budgets are genuine budgets. -/
def CertSound (A : ℕ → ℝ → ℝ) : Prop :=
  (∀ (Λ β : Type) [Fintype Λ] [DecidableEq Λ] [Fintype β] [DecidableEq β],
      WynerMSEBound (ι := Λ) (α := β) A) →
    ∀ (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ) (N : ℕ), IsLaw ν → 1 ≤ d → 0 < τ →
      CertBudget A ν d τ N → BudgetSuffices ν d τ N

/-- **Conjecture U (unification, completeness of source-only certificates).** There is a
polynomial-size Wyner budget `A` and an exponent `c` such that every source has a certificate of
cost at most a polynomial factor times its true observation complexity at a polynomially smaller
tolerance. Soundness gives the reverse inequality, so `Obs` and the certified cost would agree up
to polynomial factors in `d / τ`. -/
def UnificationConjecture : Prop :=
  ∃ (A : ℕ → ℝ → ℝ) (c : ℕ),
    (∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α],
        WynerMSEBound (ι := ι) (α := α) A) ∧
    (∀ (d : ℕ) (τ : ℝ), 1 ≤ d → 0 < τ → τ ≤ 1 → A d τ ≤ c * ((d : ℝ) / τ) ^ c) ∧
    ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
      (ν : (ι → α) → ℝ) (d : ℕ) (τ : ℝ), IsLaw ν → 1 ≤ d → 0 < τ → τ ≤ 1 →
      CertBudget A ν d τ
        (⌈(c : ℝ) * ((d : ℝ) / τ) ^ c⌉₊ *
          (1 + obs ν d (τ / ((c : ℝ) * ((d : ℝ) / τ) ^ c + 1))))

end Nightfall.Unification
