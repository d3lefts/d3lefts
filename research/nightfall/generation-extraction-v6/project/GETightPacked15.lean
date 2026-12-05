import GETightPacked15Part0
import GETightPacked15Part1
import GETightPacked15Part2
import GETightPacked15Part3
import GETightPacked15Part4
import GETightPacked15Part5
import GETightPacked15Part6
import GETightPacked15Part7

namespace Nightfall.GEv6

theorem tight_root_15_packed_eq (b : ℕ) (hb : b < 128) :
    tightRootBlock 15 b = packedTight15Block b := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_packed_15_part0 j
  · exact tight_packed_15_part1 j
  · exact tight_packed_15_part2 j
  · exact tight_packed_15_part3 j
  · exact tight_packed_15_part4 j
  · exact tight_packed_15_part5 j
  · exact tight_packed_15_part6 j
  · exact tight_packed_15_part7 j

theorem tight_root_15_packed_cover :
    ∀ x ∈ tightRootBlocks 15, x ∈ (List.range 128).flatMap packedTight15Block := by
  intro x hx
  unfold tightRootBlocks at hx
  obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  rw [← tight_root_15_packed_eq b (List.mem_range.mp hb)]
  exact hx

end Nightfall.GEv6
