import GETightPacked29Search0
import GETightPacked29Search1
import GETightPacked29Search2
import GETightPacked29Search3
import GETightPacked29Search4
import GETightPacked29Search5
import GETightPacked29Search6
import GETightPacked29Search7
import GETightPacked29

namespace Nightfall.GEv6

theorem tight_search_29_block (b : ℕ) (hb : b < 128) :
    (packedTight29Block b).all packedTight29BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_29_part0 j
  · exact tight_search_29_part1 j
  · exact tight_search_29_part2 j
  · exact tight_search_29_part3 j
  · exact tight_search_29_part4 j
  · exact tight_search_29_part5 j
  · exact tight_search_29_part6 j
  · exact tight_search_29_part7 j

theorem tight_search_29_complete : xorExcludes 6 packedTight29Candidates = true := by
  have h : packedTight29Candidates.all packedTight29BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_29_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_29_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 29 ∈ H) (hv0 : orbitRepresentative 29 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 29).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 29 _ tight_root_29_packed_cover
    tight_search_29_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
