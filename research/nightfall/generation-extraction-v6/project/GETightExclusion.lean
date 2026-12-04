import GETightOrbitRoot6
import GETightOrbitRoot9
import GETightOrbitRoot15
import GETightOrbitRoot19
import GETightOrbitRoot21
import GETightOrbitRoot29

namespace Nightfall.GEv6
open Finset

theorem tight_root_checked (i : ℕ) (hi : i ∈ tightIndices) :
    xorExcludes 6 (nextXorCandidates tightMaskList (orbitRepresentative i)) = true := by
  simp [tightIndices] at hi
  rcases hi with h|h|h|h|h|h <;> subst i
  · exact tight_root_6
  · exact tight_root_9
  · exact tight_root_15
  · exact tight_root_19
  · exact tight_root_21
  · exact tight_root_29

/-- Every XOR-closed set of order at least 128 has a nonzero element
outside the tight orbit union. This is the exhaustive exclusion
statement required after complementary slackness in Theorem 11.7. -/
theorem tight_no_seven (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x) : H.card < 128 := by
  by_contra! hcard
  obtain ⟨K,i,hi,hK,hKcard,hKT,hv,hv0,hmin⟩ :=
    tight_space_min_rep H hH (by omega) hT
  have h := xor_root_excludes 6 tightMaskList (orbitRepresentative i)
    (tight_root_checked i hi) K hK (fun x hx h0 => (mem_tightMaskList x).mpr (hKT x hx h0))
    hv hv0 hmin
  norm_num at h
  omega

end Nightfall.GEv6
