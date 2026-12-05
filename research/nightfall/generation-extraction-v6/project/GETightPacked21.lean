import GETightPacked21Part0
import GETightPacked21Part1
import GETightPacked21Part2
import GETightPacked21Part3
import GETightPacked21Part4
import GETightPacked21Part5
import GETightPacked21Part6
import GETightPacked21Part7

namespace Nightfall.GEv6

theorem tight_root_21_packed_eq (b : ℕ) (hb : b < 128) :
    tightRootBlock 21 b = packedTight21Block b := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_packed_21_part0 j
  · exact tight_packed_21_part1 j
  · exact tight_packed_21_part2 j
  · exact tight_packed_21_part3 j
  · exact tight_packed_21_part4 j
  · exact tight_packed_21_part5 j
  · exact tight_packed_21_part6 j
  · exact tight_packed_21_part7 j

theorem tight_root_21_packed_cover :
    ∀ x ∈ tightRootBlocks 21, x ∈ (List.range 128).flatMap packedTight21Block := by
  intro x hx
  unfold tightRootBlocks at hx
  obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  rw [← tight_root_21_packed_eq b (List.mem_range.mp hb)]
  exact hx

end Nightfall.GEv6
