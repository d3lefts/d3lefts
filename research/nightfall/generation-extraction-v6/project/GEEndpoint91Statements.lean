import GETensorCodeBridge
import GETensorRankBall
import GEParallelOptimum
import GEActualLocalSpan
import GEBlockAlgebraDim

/-! Candidate statement map for Corollary 9.1, source-export p. 47.
The coefficient model is the actual inverse of recursive evaluation,
not a cardinality-only match between two abstract finite spaces. -/
namespace Nightfall.GEv6.Endpoint91
open Finset Classical Nightfall.GEv6.LocalMove
open Nightfall.GEv6.TensorAxis Nightfall.GEv6.IntersectingComposition
open Nightfall.GEv6.Parallel Nightfall.GEv6.ParallelOptimum
noncomputable section

def coeff (L : ℕ) : tensorCode L ≃ₗ[ZMod 2] (BasisSites L → ZMod 2) :=
  (axisToTensor L).symm.trans
    (LinearEquiv.ofBijective (restrictLinear L) (restrictLinear_bijective L))

def parallelClaim : Prop :=
  ∀ L : ℕ, 1 ≤ L → P (tensorCode L) (2^L) = 1

def rankBallClaim : Prop :=
  ∀ (L t : ℕ) (g : tensorCode L),
    g ∈ translationBall (tensorCode L) (2^L) t ↔ InTensorRankBall L t (coeff L g)

end
end Nightfall.GEv6.Endpoint91
