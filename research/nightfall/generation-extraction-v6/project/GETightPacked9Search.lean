import GETightPacked9Search0
import GETightPacked9Search1
import GETightPacked9Search2
import GETightPacked9Search3
import GETightPacked9Search4
import GETightPacked9Search5
import GETightPacked9Search6
import GETightPacked9Search7
import GETightPacked9

namespace Nightfall.GEv6

theorem tight_search_9_block (b : ℕ) (hb : b < 128) :
    (packedTight9Block b).all packedTight9BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_9_part0 j
  · exact tight_search_9_part1 j
  · exact tight_search_9_part2 j
  · exact tight_search_9_part3 j
  · exact tight_search_9_part4 j
  · exact tight_search_9_part5 j
  · exact tight_search_9_part6 j
  · exact tight_search_9_part7 j

theorem tight_search_9_complete : xorExcludes 6 packedTight9Candidates = true := by
  have h : packedTight9Candidates.all packedTight9BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_9_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_9_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 9 ∈ H) (hv0 : orbitRepresentative 9 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 9).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 9 _ tight_root_9_packed_cover
    tight_search_9_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
