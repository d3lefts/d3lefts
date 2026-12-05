import GETightRootData

/-! Bypass the initial trie construction by using the packed orbit table
directly. This is exactly the same ordered candidate list. -/
namespace Nightfall.GEv6
def fastTightRootCandidates (i : ℕ) : List (BitVec 16) :=
  let v := orbitRepresentative i
  tightMaskList.filter fun x =>
    decide (v.toNat < x.toNat) && !x.getLsbD v.toNat.log2 && decide (isTightMask (x ^^^ v))

theorem fast_tight_root_candidates_eq (i : ℕ) :
    nextXorCandidates tightMaskList (orbitRepresentative i) = fastTightRootCandidates i := by
  unfold nextXorCandidates nextXorCandidatesWith fastTightRootCandidates
  congr 1
  funext x
  have h := trieOfList_correct tightMaskList (x ^^^ orbitRepresentative i)
  rw [mem_tightMaskList] at h
  by_cases ht : isTightMask (x ^^^ orbitRepresentative i)
  · rw [h.mpr ht]
    simp only [decide_true]
  · have hf : trieMember 16 (trieOfList tightMaskList)
        (x ^^^ orbitRepresentative i).toNat = false := by
      cases he : trieMember 16 (trieOfList tightMaskList)
          (x ^^^ orbitRepresentative i).toNat
      · rfl
      · exact False.elim (ht (h.mp he))
    rw [hf]
    simp only [decide_false]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tight_fast_root_29 :
    xorExcludes 6 (fastTightRootCandidates 29) = true := by
  decide +kernel

theorem tight_fast_root_29_transport :
    xorExcludes 6 (nextXorCandidates tightMaskList (orbitRepresentative 29)) = true := by
  rw [fast_tight_root_candidates_eq]
  exact tight_fast_root_29

end Nightfall.GEv6
