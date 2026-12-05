import GETightPacked15Search0
import GETightPacked15Search1
import GETightPacked15Search2
import GETightPacked15Search3
import GETightPacked15Search4
import GETightPacked15Search5
import GETightPacked15Search6
import GETightPacked15Search7
import GETightPacked15

namespace Nightfall.GEv6

theorem tight_search_15_block (b : ℕ) (hb : b < 128) :
    (packedTight15Block b).all packedTight15BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_15_part0 j
  · exact tight_search_15_part1 j
  · exact tight_search_15_part2 j
  · exact tight_search_15_part3 j
  · exact tight_search_15_part4 j
  · exact tight_search_15_part5 j
  · exact tight_search_15_part6 j
  · exact tight_search_15_part7 j

theorem tight_search_15_complete : xorExcludes 6 packedTight15Candidates = true := by
  have h : packedTight15Candidates.all packedTight15BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_15_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_15_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 15 ∈ H) (hv0 : orbitRepresentative 15 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 15).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 15 _ tight_root_15_packed_cover
    tight_search_15_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
