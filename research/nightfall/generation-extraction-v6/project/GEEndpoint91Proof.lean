import GEEndpoint91Statements
import GETensorCompositionManuscript

namespace Nightfall.GEv6.TensorAxis
open Finset Classical Real
open Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Intersecting
open Nightfall.GEv6.IntersectingComposition Nightfall.GEv6.WeylRank
open Nightfall.GEv6.BlockAlgebraDim Nightfall.GEv6.BlockProductSupport
noncomputable section

theorem tensor_composition : tensorCompositionClaim := by
  intro L hL
  refine ⟨tensorCode_move_span_dimension L,tensorCode_parallel_index L,
    tensorCode_parallel_cost_bits L,tensorCode_component_entropy_bits L,
    tensorCode_direct_rank L,tensorCode_generated_algebra_dimension L,?_,
    tensorCode_observable_gap_bits L,?_⟩
  · intro t ht
    cases t with
    | zero => omega
    | succ t => exact tensorCode_rank_filtration L t
  · intro x y t
    exact withinMoves_iff_tensorRank L t x y

end
end Nightfall.GEv6.TensorAxis
