import GETensorCodeBridge
import GETensorRankBall
import GEParallelOptimum
import GEBlockAlgebraDim

/-! Actual code and coefficient interfaces for the frozen §9.1 proposition.
No theorem-specific assumptions or proof endpoints in this module. -/
namespace Nightfall.GEv6.TensorAxis
open Finset Classical Real
open Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Intersecting
open Nightfall.GEv6.IntersectingComposition Nightfall.GEv6.WeylRank
open Nightfall.GEv6.BlockAlgebraDim Nightfall.GEv6.BlockProductSupport
noncomputable section

def complementLabel (i : Fin 3) : Fin 3 := if i=0 then 1 else if i=1 then 0 else 2

def complementSite : (L : ℕ) → Sites L → Sites L
  | 0, r => r
  | L+1, (i,r) => (complementLabel i,complementSite L r)

def codeCoefficientEquiv (L : ℕ) : tensorCode L ≃ₗ[ZMod 2] (BasisSites L → ZMod 2) :=
  (axisToTensor L).symm.trans (LinearEquiv.ofBijective (restrictLinear L) (restrictLinear_bijective L))

def coefficientRankBall (L t : ℕ) : Finset (BasisSites L → ZMod 2) := by
  classical
  exact univ.filter (InTensorRankBall L t)

/-- Exact length with legal self-loops, hence reachability in at most t moves. -/
def TensorWithinMoves (L : ℕ) : ℕ → tensorCode L → tensorCode L → Prop
  | 0, x, y => x = y
  | t+1, x, y => ∃ z : tensorCode L,
      TensorWithinMoves L t x z ∧ Move (tensorCode L) (2^L) z.val y.val

end
end Nightfall.GEv6.TensorAxis
