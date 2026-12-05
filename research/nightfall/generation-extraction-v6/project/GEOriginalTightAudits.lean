import GETightBlockCover

namespace Nightfall.GEv6

/-- A checked exclusion on a covering list also checks the original
candidate list. The smaller list is duplicate-free, so its length cannot
inflate the search cutoff. This preserves the original Boolean audits. -/
theorem xor_cover_check {n : ℕ} (d : ℕ) (C D : List (BitVec n))
    (hn : C.Nodup) (hsub : ∀ x ∈ C, x ∈ D) (hd : xorExcludes d D = true) :
    xorExcludes d C = true := by
  induction d generalizing C D with
  | zero => simp [xorExcludes] at hd
  | succ d ih =>
    have hlen : C.length ≤ D.length := by
      have hs : C.toFinset ⊆ D.toFinset := by
        intro x hx
        exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      calc
        _ = C.toFinset.card := (List.toFinset_card_of_nodup hn).symm
        _ ≤ _ := (Finset.card_le_card hs).trans (List.toFinset_card_le D)
    rw [xorExcludes] at hd ⊢
    split
    · rfl
    · rename_i hlarge
      have hlargeD : ¬ D.length < 2^(d+1)-1 := by omega
      rw [if_neg hlargeD] at hd
      apply List.all_eq_true.mpr
      intro v hv
      change xorExcludes d (nextXorCandidates C v) = true
      apply ih (C := nextXorCandidates C v) (D := nextXorCandidates D v)
      · exact hn.filter _
      · intro x hx
        rcases (mem_nextXorCandidates C v x).mp hx with ⟨h1,h2,h3,h4⟩
        exact (mem_nextXorCandidates D v x).mpr ⟨hsub _ h1,h2,h3,hsub _ h4⟩
      · exact List.all_eq_true.mp hd v (hsub v hv)

theorem tight_mask_list_nodup : tightMaskList.Nodup := by
  unfold tightMaskList
  apply List.Nodup.filter
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy he
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  have h := congrArg BitVec.toNat he
  simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using h

private theorem next_nodup {n : ℕ} (C : List (BitVec n)) (v : BitVec n) (hn : C.Nodup) :
    (nextXorCandidates C v).Nodup := hn.filter _

set_option maxRecDepth 8000 in
theorem tight_root_bool_of_cover (i : ℕ) (D : List (BitVec 16))
    (hcover : ∀ x ∈ tightRootBlocks i, x ∈ D) (hcheck : xorExcludes 6 D = true) :
    xorExcludes 6 (nextXorCandidates tightMaskList (orbitRepresentative i)) = true :=
  xor_cover_check 6 (nextXorCandidates tightMaskList (orbitRepresentative i)) D
    (next_nodup tightMaskList (orbitRepresentative i) tight_mask_list_nodup)
    (fun x hx => hcover x ((tight_root_block_contains i x).mpr hx)) hcheck

end Nightfall.GEv6
