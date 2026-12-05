import GETightPacked6Search0
import GETightPacked6Search1
import GETightPacked6Search2
import GETightPacked6Search3
import GETightPacked6Search4
import GETightPacked6Search5
import GETightPacked6Search6
import GETightPacked6Search7
import GETightPacked6

namespace Nightfall.GEv6

theorem tight_search_6_block (b : ℕ) (hb : b < 128) :
    (packedTight6Block b).all packedTight6BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_6_part0 j
  · exact tight_search_6_part1 j
  · exact tight_search_6_part2 j
  · exact tight_search_6_part3 j
  · exact tight_search_6_part4 j
  · exact tight_search_6_part5 j
  · exact tight_search_6_part6 j
  · exact tight_search_6_part7 j

theorem tight_search_6_complete : xorExcludes 6 packedTight6Candidates = true := by
  have h : packedTight6Candidates.all packedTight6BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_6_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_6_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 6 ∈ H) (hv0 : orbitRepresentative 6 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 6).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 6 _ tight_root_6_packed_cover
    tight_search_6_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
