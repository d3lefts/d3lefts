import GEXorExclusionCore
import GEOrbitWitnessData

/-! The actual tight set and symmetry reduction to six smallest
representatives. The search is an exhaustive exact negative certificate,
not a conjectural solver status. -/
namespace Nightfall.GEv6
open Finset

def tightIndices : List ℕ := [6,9,15,19,21,29]

def isTightMask (x : BitVec 16) : Prop := orbitIndex x ∈ tightIndices
instance (x : BitVec 16) : Decidable (isTightMask x) := by unfold isTightMask; infer_instance

def tightMaskList : List (BitVec 16) :=
  ((List.range 65536).map (BitVec.ofNat 16)).filter (fun x => decide (isTightMask x))

theorem mem_tightMaskList (x : BitVec 16) : x ∈ tightMaskList ↔ isTightMask x := by
  have hx : x ∈ (List.range 65536).map (BitVec.ofNat 16) := by
    apply List.mem_map.mpr
    exact ⟨x.toNat,List.mem_range.mpr x.isLt,by simp⟩
  simp [tightMaskList,List.mem_filter,hx]


end Nightfall.GEv6
