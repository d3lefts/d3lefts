import Statements

namespace BranchMagic

/-- Histories are stored newest first. Each step can depend on all prior replies. -/
inductive LegalHistory {X : Type} (read : List ℝ → X → ℝ) (δ : ℝ) (x : X) :
    ℕ → List ℝ → Prop where
  | nil : LegalHistory read δ x 0 []
  | step {n : ℕ} {h : List ℝ} (a : ℝ) :
      LegalHistory read δ x n h →
      |a - read h x| ≤ δ →
      LegalHistory read δ x (n + 1) (a :: h)

/-- Corrected Proposition 6.6: a segment of length L is represented by its
distance parameter from its initial point. All chosen readouts are
M-Lipschitz on K, which includes bounded linear repertoires on Euclidean
space. The decoder may be arbitrary, with values in the ambient space.
The bound holds at every finite reading budget and every δ ≥ 0. -/
def prop66Corrected : Prop :=
  ∀ (X : Type) [MetricSpace X] (K : Set X) (s : ℝ → X)
    (L M δ : ℝ) (n : ℕ) (read : List ℝ → X → ℝ)
    (decode : List ℝ → X),
    0 < L → 0 < M → 0 ≤ δ →
    (∀ t : ℝ, 0 ≤ t → t ≤ L → s t ∈ K) →
    (∀ t : ℝ, 0 ≤ t → t ≤ L → dist (s 0) (s t) = t) →
    (∀ h : List ℝ, ∀ x ∈ K, ∀ y ∈ K,
      |read h x - read h y| ≤ M * dist x y) →
    ∃ x ∈ K, ∃ h : List ℝ, LegalHistory read δ x n h ∧
      min (δ / M) (L / 2) ≤ dist x (decode h)

end BranchMagic
