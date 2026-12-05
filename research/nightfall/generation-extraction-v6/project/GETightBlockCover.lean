import GETightRootData

/-! Divide the initial candidates into bounded verification blocks. The
coverage theorem is arithmetic and does not reduce the 65,536 masks. -/
namespace Nightfall.GEv6

def tightRootKeep (i : ℕ) (x : BitVec 16) : Bool :=
  let v := orbitRepresentative i
  decide (isTightMask x ∧ v.toNat < x.toNat ∧
    x.getLsbD v.toNat.log2 = false ∧ isTightMask (x ^^^ v))

def tightRootBlock (i b : ℕ) : List (BitVec 16) :=
  ((List.range 512).map (fun j => BitVec.ofNat 16 (512*b+j))).filter (tightRootKeep i)

def tightRootBlocks (i : ℕ) : List (BitVec 16) :=
  (List.range 128).flatMap (tightRootBlock i)

theorem tight_root_block_contains (i : ℕ) (x : BitVec 16) :
    x ∈ tightRootBlocks i ↔
      x ∈ nextXorCandidates tightMaskList (orbitRepresentative i) := by
  rw [mem_nextXorCandidates,mem_tightMaskList,mem_tightMaskList]
  unfold tightRootBlocks tightRootBlock tightRootKeep
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    have hn : x.toNat < 65536 := x.isLt
    have hb : x.toNat / 512 < 128 := by omega
    have hj : x.toNat % 512 < 512 := Nat.mod_lt _ (by decide)
    have he : 512 * (x.toNat / 512) + x.toNat % 512 = x.toNat := by omega
    refine ⟨x.toNat / 512, List.mem_range.mpr hb,
      ⟨x.toNat % 512, List.mem_range.mpr hj, ?_⟩, h⟩
    rw [he]
    simp

/-- A computationally checked cover of the blocked candidate list excludes
an actual subspace of dimension seven whose minimum is the chosen root. -/
theorem tight_root_excludes_from_cover (i : ℕ) (C : List (BitVec 16))
    (hcover : ∀ x ∈ tightRootBlocks i, x ∈ C)
    (hcheck : xorExcludes 6 C = true)
    (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative i ∈ H) (hv0 : orbitRepresentative i ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative i).toNat ≤ x.toNat) :
    H.card < 128 := by
  let v := orbitRepresentative i
  have half := pivot_half_card H hH v hv v.toNat.log2 (leading_pivot_one v hv0)
  have hCandidates := half_candidates H hH tightMaskList
    (fun x hx hn => (mem_tightMaskList x).mpr (hT x hx hn)) v hv hv0 hmin
  have hlt := xor_excludes_sound 6 C hcheck (pivotHalf H v.toNat.log2)
    (pivot_half_space H hH _) (fun x hx hn =>
      hcover x ((tight_root_block_contains i x).mpr (hCandidates x hx hn)))
  norm_num at hlt
  omega

end Nightfall.GEv6
