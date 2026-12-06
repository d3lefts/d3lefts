import GECommonSubcode

/-! Frozen candidate specification for the actual invariant-law generator
bridge in Corollary 5.8 (source-export p. 21). This is one component,
not the whole query-simulation corollary. -/
namespace Nightfall.GEv6.Endpoint58
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Mix
noncomputable section

def invariantGenerationClaim : Prop :=
  ∀ (n : ℕ) (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
    (∀ x (c : C), p (x + c.val) = p x) →
    mixture p (affineRow C) = p ∧
    generatorInfo p (affineRow C) = entropy (sliceMass (cosetSet C) p)

end
end Nightfall.GEv6.Endpoint58
