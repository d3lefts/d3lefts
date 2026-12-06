import GETensorCompositionModel

/-! Candidate frozen proposition type, source-export pp. 47–48,
Corollary 9.1. Independent statement review remains required. -/
namespace Nightfall.GEv6.TensorAxis
open Finset Classical Real
open Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Intersecting
open Nightfall.GEv6.IntersectingComposition Nightfall.GEv6.WeylRank
open Nightfall.GEv6.BlockAlgebraDim Nightfall.GEv6.BlockProductSupport
noncomputable section

def tensorCompositionClaim : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    Module.finrank (ZMod 2) (lowSpan (tensorCode L) (2^L)) = 2^L ∧
    P (tensorCode L) (2^L) = 1 ∧
    blockCost (2^L) (uniformCode (tensorCode L)) / Real.log 2 = (2:ℝ)^L-1 ∧
    (∑ c ∈ (codeSet (tensorCode L)).image (label (tensorCode L) (2^L)),
      Real.negMulLog ((((codeSet (tensorCode L)).filter
        (fun y => label (tensorCode L) (2^L) y = c)).card : ℝ) /
        (codeSet (tensorCode L)).card)) / Real.log 2 = 0 ∧
    Module.finrank ℂ (Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L))) =
      (1+3^L)*2^((2:ℕ)^L) ∧
    Module.finrank ℂ (Nightfall.GEv6.CompressedCenter.genAlg
      (codeSet (tensorCode L)) (2^L)) = (2^((2:ℕ)^L))^2 ∧
    (∀ t : ℕ, 1 ≤ t →
      Module.finrank ℂ ↥((Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L)))^t :
          Submodule ℂ (Matrix (tensorCode L) (tensorCode L) ℂ)) =
        (coefficientRankBall L t).card * 2^((2:ℕ)^L)) ∧
    Real.log ((Module.finrank ℂ (Nightfall.GEv6.CompressedCenter.genAlg
      (codeSet (tensorCode L)) (2^L)) : ℝ) /
      (Module.finrank ℂ (Submodule.span ℂ (compressedPaulis (tensorCode L) (2^L))) : ℝ)) /
      Real.log 2 = (2:ℝ)^L - Real.log (1+(3:ℝ)^L)/Real.log 2 ∧
    (∀ (x y : tensorCode L) (t : ℕ), TensorWithinMoves L t x y ↔
      InTensorRankBall L t (codeCoefficientEquiv L y - codeCoefficientEquiv L x))

end
end Nightfall.GEv6.TensorAxis
