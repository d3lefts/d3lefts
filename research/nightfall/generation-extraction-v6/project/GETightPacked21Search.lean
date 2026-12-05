import GETightPacked21Search0
import GETightPacked21Search1
import GETightPacked21Search2
import GETightPacked21Search3
import GETightPacked21Search4
import GETightPacked21Search5
import GETightPacked21Search6
import GETightPacked21Search7
import GETightPacked21

namespace Nightfall.GEv6

theorem tight_search_21_block (b : ℕ) (hb : b < 128) :
    (packedTight21Block b).all packedTight21BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_21_part0 j
  · exact tight_search_21_part1 j
  · exact tight_search_21_part2 j
  · exact tight_search_21_part3 j
  · exact tight_search_21_part4 j
  · exact tight_search_21_part5 j
  · exact tight_search_21_part6 j
  · exact tight_search_21_part7 j

theorem tight_search_21_complete : xorExcludes 6 packedTight21Candidates = true := by
  have h : packedTight21Candidates.all packedTight21BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_21_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_21_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 21 ∈ H) (hv0 : orbitRepresentative 21 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 21).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 21 _ tight_root_21_packed_cover
    tight_search_21_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
