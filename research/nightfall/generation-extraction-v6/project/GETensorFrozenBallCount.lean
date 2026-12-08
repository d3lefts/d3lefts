import GETensorExactTwoBall
import GETensorDepthLimit

namespace Nightfall.GEv6.TensorAxis
open Finset Filter
open scoped Topology

noncomputable def tensorBallSize (L k : ℕ) : ℕ :=
  Nat.card {f : Coefficients L // InTensorRankBall L k f}

theorem actual_tensor_binomial_bound (L k : ℕ) :
    tensorBallSize L k ≤ ∑ j ∈ Finset.range (k+1), (3^L : ℕ).choose j := by
  classical
  let R : Finset (Coefficients L) := Finset.univ.image (tensorCoefficient L)
  have hR (f : Coefficients L) : PureCoefficient L f ↔ f ∈ R := by
    rw [pure_coefficient_iff_original_row]
    constructor
    · rintro ⟨s,hs⟩
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩
    · intro h
      obtain ⟨s,_,hs⟩ := Finset.mem_image.mp h
      exact ⟨s,hs⟩
  have hCard : R.card = 3^L := by
    change (Finset.univ.image (tensorCoefficient L)).card = _
    rw [Finset.card_image_of_injective _ (tensor_coefficient_injective L),
      Finset.card_univ,ternary_sites_card]
  have hBall : {f : Coefficients L | InTensorRankBall L k f} =
      RankBallCount.repeatedBall R k := by
    ext f
    change InTensorRankBall L k f ↔ f ∈ RankBallCount.repeatedBall R k
    change (∃ cs : List (Coefficients L), cs.length ≤ k ∧
      (∀ s ∈ cs, PureCoefficient L s) ∧ cs.sum = f) ↔
      (∃ cs : List (Coefficients L), cs.length ≤ k ∧ (∀ s ∈ cs, s ∈ R) ∧ cs.sum = f)
    simp_rw [hR]
  have hchar : ∀ f : Coefficients L, f+f=0 := by
    intro f
    funext x
    change f x + f x = 0
    exact (show ∀ z : ZMod 2, z+z=0 by decide) (f x)
  have h := RankBallCount.repeatedBall_card_le hchar R k
  rw [hCard,← hBall] at h
  exact h

/-- The actual all-depth radius-two cardinality and asymptotic budget
conclusion. The eventual lower bound for every q below the threshold
states the extended-real liminf inequality even for unbounded sequences. -/
theorem exact_frozen_rank_ball_proposition (L : ℕ) :
    (let n : ℝ := (3:ℕ)^L
     (tensorBallSize L 2 : ℝ) =
       1+n+(n/2*(n-1-2*(L:ℝ)) - (4*n/3)*(L.choose 2))) ∧
    (∀ k, tensorBallSize L k ≤ ∑ j ∈ Finset.range (k+1), (3^L : ℕ).choose j) ∧
    (∀ (t : ℕ → ℕ) (c : ℝ), 0 < c →
      (∀ᶠ j in atTop, c * (2:ℝ)^((2:ℕ)^j) ≤ (tensorBallSize j (t j):ℝ)) →
      ∀ q : ℝ, q < Real.log 2 / Real.log (3/2) →
        ∀ᶠ j in atTop, q < (t j : ℝ) * j / (2:ℝ)^j) := by
  refine ⟨?_,actual_tensor_binomial_bound L,?_⟩
  · dsimp only
    unfold tensorBallSize
    rw [Nat.card_eq_fintype_card]
    exact (exact_tensor_two_ball L).2
  · intro t c hc hcover q hq
    apply RankBallCount.tensor_depth_eventually t (fun j => (tensorBallSize j (t j):ℝ)) c hc hcover _ q hq
    filter_upwards with j
    exact_mod_cast actual_tensor_binomial_bound j (t j)

end Nightfall.GEv6.TensorAxis
