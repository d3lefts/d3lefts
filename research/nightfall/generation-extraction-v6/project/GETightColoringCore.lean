import GETightBlockCover

/-! An independently checked coloring certificate replaces recursive
exhaustive search. All quotient-subspace nonzero vectors form a clique
because their pairwise XORs remain nonzero and in the quotient. -/
namespace Nightfall.GEv6
open Finset

def xorColorCheck {n : ℕ} (C : List (BitVec n))
    (colors : List (List (BitVec n))) : Bool :=
  let cover := trieOfList colors.flatten
  let tr := trieOfList C
  C.all (fun x => trieMember n cover x.toNat) &&
    colors.all (fun cls => cls.all (fun x => cls.all (fun y =>
      (x == y) || !trieMember n tr (x ^^^ y).toNat)))

theorem xor_color_card {n : ℕ} (C : List (BitVec n)) :
    ∀ (colors : List (List (BitVec n))) (A : Finset (BitVec n)),
      (∀ x ∈ A, x ∈ colors.flatten) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ^^^ y ∈ C) →
      (∀ cls ∈ colors, ∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → x ^^^ y ∉ C) →
      A.card ≤ colors.length := by
  intro colors
  induction colors with
  | nil =>
      intro A hA _ _
      by_contra! h
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by simpa using h)
      simpa using hA x hx
  | cons cls rest ih =>
      intro A hA hclique hclasses
      have hrest : ∀ cs ∈ rest, ∀ x ∈ cs, ∀ y ∈ cs, x ≠ y → x ^^^ y ∉ C :=
        fun cs hc => hclasses cs (List.mem_cons_of_mem _ hc)
      by_cases he : ∃ x ∈ A, x ∈ cls
      · obtain ⟨x,hx,hxc⟩ := he
        have hcov : ∀ y ∈ A.erase x, y ∈ rest.flatten := by
          intro y hy
          have hyr := Finset.mem_erase.mp hy
          have hm := hA y hyr.2
          simp only [List.flatten_cons, List.mem_append] at hm
          rcases hm with hyc | hyc
          · exact False.elim (hclasses cls (by simp) y hyc x hxc hyr.1
              (hclique y hyr.2 x hx hyr.1))
          · exact hyc
        have hb := ih (A.erase x) hcov
          (fun a ha b hb hn => hclique a (Finset.mem_erase.mp ha).2 b
            (Finset.mem_erase.mp hb).2 hn) hrest
        rw [Finset.card_erase_of_mem hx] at hb
        simp only [List.length_cons]
        omega
      · have hcov : ∀ y ∈ A, y ∈ rest.flatten := by
          intro y hy
          have hm := hA y hy
          simp only [List.flatten_cons, List.mem_append] at hm
          exact hm.resolve_left (fun hyc => he ⟨y,hy,hyc⟩)
        have hb := ih A hcov hclique hrest
        simp only [List.length_cons]
        omega

theorem xor_color_checked_card {n : ℕ} (C : List (BitVec n))
    (colors : List (List (BitVec n))) (A : Finset (BitVec n))
    (hs : xorColorCheck C colors = true)
    (hA : ∀ x ∈ A, x ∈ C)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ^^^ y ∈ C) :
    A.card ≤ colors.length := by
  simp only [xorColorCheck, Bool.and_eq_true] at hs
  obtain ⟨hcover,hcol⟩ := hs
  apply xor_color_card C colors A
  · intro x hx
    exact (trieOfList_correct colors.flatten x).mp (List.all_eq_true.mp hcover x (hA x hx))
  · exact hc
  · intro cls hcls x hx y hy hn hmem
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcol cls hcls) x hx) y hy
    have ht := (trieOfList_correct C (x ^^^ y)).mpr hmem
    have hf : (x == y) = false := beq_eq_false_iff_ne.mpr hn
    have ht' : trieMember n (trieOfList C) (x.toNat ^^^ y.toNat) = true := by
      simpa using ht
    simp [hf, ht'] at h

theorem tight_root_excludes_from_coloring (i : ℕ) (C : List (BitVec 16))
    (colors : List (List (BitVec 16)))
    (hcover : ∀ x ∈ tightRootBlocks i, x ∈ C)
    (hcheck : xorColorCheck C colors = true) (hlen : colors.length ≤ 62)
    (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x)
    (hv : orbitRepresentative i ∈ H) (hv0 : orbitRepresentative i ≠ 0)
    (hmin : ∀ x ∈ H, x ≠ 0 → (orbitRepresentative i).toNat ≤ x.toNat) :
    H.card < 128 := by
  let v := orbitRepresentative i
  let P := pivotHalf H v.toNat.log2
  have hP : XorSpace P := pivot_half_space H hH _
  have hhalf : 2 * P.card = H.card :=
    pivot_half_card H hH v hv v.toNat.log2 (leading_pivot_one v hv0)
  have hCandidates := half_candidates H hH tightMaskList
    (fun x hx hn => (mem_tightMaskList x).mpr (hT x hx hn)) v hv hv0 hmin
  have hmem : ∀ x ∈ P, x ≠ 0 → x ∈ C := fun x hx hn =>
    hcover x ((tight_root_block_contains i x).mpr (hCandidates x hx hn))
  have hbound := xor_color_checked_card C colors (P.erase 0) hcheck
    (fun x hx => hmem x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
    (fun x hx y hy hn => hmem (x ^^^ y)
      (hP.2 x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2)
      (fun hz => hn (BitVec.xor_eq_zero_iff.mp hz)))
  rw [Finset.card_erase_of_mem hP.1] at hbound
  omega

end Nightfall.GEv6
