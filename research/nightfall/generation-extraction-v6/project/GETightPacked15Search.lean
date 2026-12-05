import GETightPacked15SearchSmall0
import GETightPacked15SearchSmall1
import GETightPacked15SearchSmall2
import GETightPacked15SearchSmall3
import GETightPacked15SearchSmall4
import GETightPacked15SearchSmall5
import GETightPacked15SearchSmall6
import GETightPacked15SearchSmall7
import GETightPacked15SearchSmall8
import GETightPacked15SearchSmall9
import GETightPacked15SearchSmall10
import GETightPacked15SearchSmall11
import GETightPacked15SearchSmall12
import GETightPacked15SearchSmall13
import GETightPacked15SearchSmall14
import GETightPacked15SearchSmall15
import GETightPacked15SearchSmall16
import GETightPacked15SearchSmall17
import GETightPacked15SearchSmall18
import GETightPacked15SearchSmall19
import GETightPacked15SearchSmall20
import GETightPacked15SearchSmall21
import GETightPacked15SearchSmall22
import GETightPacked15SearchSmall23
import GETightPacked15SearchSmall24
import GETightPacked15SearchSmall25
import GETightPacked15SearchSmall26
import GETightPacked15SearchSmall27
import GETightPacked15SearchSmall28
import GETightPacked15SearchSmall29
import GETightPacked15SearchSmall30
import GETightPacked15SearchSmall31
import GETightPacked15

namespace Nightfall.GEv6

theorem tight_search_15_block (b : ℕ) (hb : b < 128) :
    (packedTight15Block b).all packedTight15BranchCheck = true := by
  let q : ℕ := b / 4
  let j : Fin 4 := ⟨b % 4, Nat.mod_lt _ (by decide)⟩
  have hq : q < 32 := by dsimp [q]; omega
  have hr : 4 * q + j.val = b := by dsimp [q,j]; omega
  rw [← hr]
  interval_cases q
  · exact tight_search_15_small0 j
  · exact tight_search_15_small1 j
  · exact tight_search_15_small2 j
  · exact tight_search_15_small3 j
  · exact tight_search_15_small4 j
  · exact tight_search_15_small5 j
  · exact tight_search_15_small6 j
  · exact tight_search_15_small7 j
  · exact tight_search_15_small8 j
  · exact tight_search_15_small9 j
  · exact tight_search_15_small10 j
  · exact tight_search_15_small11 j
  · exact tight_search_15_small12 j
  · exact tight_search_15_small13 j
  · exact tight_search_15_small14 j
  · exact tight_search_15_small15 j
  · exact tight_search_15_small16 j
  · exact tight_search_15_small17 j
  · exact tight_search_15_small18 j
  · exact tight_search_15_small19 j
  · exact tight_search_15_small20 j
  · exact tight_search_15_small21 j
  · exact tight_search_15_small22 j
  · exact tight_search_15_small23 j
  · exact tight_search_15_small24 j
  · exact tight_search_15_small25 j
  · exact tight_search_15_small26 j
  · exact tight_search_15_small27 j
  · exact tight_search_15_small28 j
  · exact tight_search_15_small29 j
  · exact tight_search_15_small30 j
  · exact tight_search_15_small31 j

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
