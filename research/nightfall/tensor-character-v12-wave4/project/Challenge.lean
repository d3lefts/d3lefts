import Models

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
set_option maxHeartbeats 10000000
theorem tensor_independent {B P K : Type*} [Fintype B]
    (p : B → P → F2) (b : B → K → F2)
    (hp : LinearIndependent F2 p) (hb : ∀ i, b i ≠ 0) :
    LinearIndependent F2 (tens p b) := by sorry

theorem tensor_rank_mono {I P K : Type*} [Fintype I] [Fintype P] [Fintype K]
    (p : I → P → F2) (b : I → K → F2) (hb : ∀ i, b i ≠ 0) :
    rowRank p ≤ rowRank (tens p b) := by sorry

theorem rank_equal_splits {I P K : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [Fintype K]
    (p : I → P → F2) (b : I → K → F2) (hb : ∀ i, b i ≠ 0)
    (heq : rowRank (tens p b) = rowRank p) (v : K → F2) :
    Splits p (univ.filter (fun i => b i = v)) := by sorry

theorem splits_extend {I P K : Type*} [Fintype I]
    (p : I → P → F2) (b : I → K → F2) (A : Finset I)
    (hs : Splits p A) : Splits (tens p b) A := by sorry

theorem prefix_splits_of_le {I K : Type*} [Fintype I]
    (f : I → ℕ → K → F2) (A : Finset I) (j L : ℕ)
    (hj : j ≤ L) (hs : Splits (prefixTensor f j) A) :
    Splits (prefixTensor f L) A := by sorry

theorem prefix_initial_rank {I K : Type*} [Nonempty I]
    (f : I → ℕ → K → F2) : rowRank (prefixTensor f 0) = 1 := by sorry

theorem connected_locality {I K : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0)
    (hcon : Connected (prefixTensor f L)) :
    ((range L).filter (Varying f)).card + 1 ≤ rowRank (prefixTensor f L) := by sorry

theorem normalized_loss_range (P G W : ℝ) (hp : 0 ≤ P ∧ P ≤ 1)
    (hW : 0 ≤ W) (hg : |G| ≤ W) :
    0 ≤ (P-G)^2/(1+W)^2 ∧ (P-G)^2/(1+W)^2 ≤ 1 := by sorry

theorem risk_discrepancy_transfer {X : Type*} [Fintype X]
    (mu nu P G : X → ℝ) (W r D : ℝ) (hW : 0 ≤ W)
    (hmu : ∑ x, mu x*(P x-G x)^2 ≤ r)
    (hdisc : |(∑ x, nu x*((P x-G x)^2/(1+W)^2)) -
      (∑ x, mu x*((P x-G x)^2/(1+W)^2))| ≤ D) :
    ∑ x, nu x*(P x-G x)^2 ≤ r+(1+W)^2*D := by sorry

theorem weighted_markov {X : Type*} [Fintype X] (p E : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (eps delta : ℝ) (heps : 0 < eps)
    (hr : ∑ x, p x*(E x)^2 ≤ eps^2*delta) :
    ∑ x ∈ univ.filter (fun x => eps < |E x|), p x ≤ delta := by sorry

end Nightfall.TensorCharacterV12.Wave4
