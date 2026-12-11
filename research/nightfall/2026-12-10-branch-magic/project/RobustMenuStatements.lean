import Mathlib

namespace BranchMagic

/-- Theorem 6.4's robust finite-menu mechanism on a compact metric
domain, for a metric prefix space. The final menu reads real scalars.
Every exact prefix fibre admits an injective menu choice. For every
epsilon a single positive tolerance works for every noisy prefix.
The set of consistent states, after an admissible selected final
reading, has diameter less than epsilon. -/
def robustMenuSeparation : Prop :=
  ∀ (X Y I : Type) [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [Fintype I] [Nonempty I] (B : X → Y) (g : I → X → ℝ),
    Continuous B → (∀ i, Continuous (g i)) →
    (∀ y ∈ Set.range B, ∃ i, ∀ x z, B x=y → B z=y → g i x=g i z → x=z) →
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
      ∀ y : Y, ∃ i : I, ∀ x z : X,
        dist (B x) y ≤ δ → dist (B z) y ≤ δ →
        dist (g i x) (g i z) ≤ 2*δ → dist x z < ε

/-- A decoder for adversarially perturbed prefix and last readout.
The selector is chosen only from the noisy prefix; reconstruction
may use both noisy replies. Values at impossible histories are arbitrary. -/
def robustMenuDecoder : Prop :=
  ∀ (X Y I : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [Fintype I] [Nonempty I] (B : X → Y) (g : I → X → ℝ),
    Continuous B → (∀ i, Continuous (g i)) →
    (∀ y ∈ Set.range B, ∃ i, ∀ x z, B x=y → B z=y → g i x=g i z → x=z) →
    ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
      ∃ (select : Y → I) (decode : Y → ℝ → X),
      ∀ (x : X) (y : Y) (a : ℝ),
        dist (B x) y ≤ δ → dist (g (select y) x) a ≤ δ →
        dist x (decode y a) < ε

end BranchMagic
