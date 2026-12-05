import GETightPacked19Search0
import GETightPacked19Search1
import GETightPacked19Search2
import GETightPacked19Search3
import GETightPacked19Search4
import GETightPacked19Search5
import GETightPacked19Search6
import GETightPacked19Search7
import GETightPacked19

namespace Nightfall.GEv6

theorem tight_search_19_block (b : ℕ) (hb : b < 128) :
    (packedTight19Block b).all packedTight19BranchCheck = true := by
  let q : ℕ := b / 16
  let j : Fin 16 := ⟨b % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 8 := by dsimp [q]; omega
  have hr : 16 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_19_part0 j
  · exact tight_search_19_part1 j
  · exact tight_search_19_part2 j
  · exact tight_search_19_part3 j
  · exact tight_search_19_part4 j
  · exact tight_search_19_part5 j
  · exact tight_search_19_part6 j
  · exact tight_search_19_part7 j

theorem tight_search_19_complete : xorExcludes 6 packedTight19Candidates = true := by
  have h : packedTight19Candidates.all packedTight19BranchCheck = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact List.all_eq_true.mp (tight_search_19_block b (List.mem_range.mp hb)) x hx
  rw [xorExcludes]
  split
  · rfl
  · exact h

theorem tight_root_19_from_packed (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative 19 ∈ H) (hv0 : orbitRepresentative 19 ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative 19).toNat ≤ x.toNat) :
    H.card < 128 :=
  tight_root_excludes_from_cover 19 _ tight_root_19_packed_cover
    tight_search_19_complete H hH hT hv hv0 hmin

end Nightfall.GEv6
