import GETightPacked6Search
import GETightPacked9Search
import GETightPacked15Search
import GETightPacked19Search
import GETightPacked21Search
import GETightPacked29Search
import GEAnnihilatorWitnesses
import GEOrbitRealization

/-! The actual tight set and symmetry reduction to six smallest
representatives. The search is an exhaustive exact negative certificate,
not a conjectural solver status. -/
namespace Nightfall.GEv6
open Finset

theorem tight_mask_invariant (g : ℕ) (hg : g < 11) (x : BitVec 16) :
    isTightMask (orbitGenerator g x) ↔ isTightMask x := by
  unfold isTightMask
  rw [orbit_index_invariant g hg]

theorem xorSpace_image_gen (H : Finset (BitVec 16)) (hH : XorSpace H)
    (g : ℕ) (hg : g < 11) : XorSpace (H.image (orbitGenerator g)) := by
  refine ⟨Finset.mem_image.mpr ⟨0,hH.1,orbitGenerator_zero g hg⟩,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨a ^^^ b,hH.2 a ha b hb,orbitGenerator_xor g hg a b⟩

theorem xorSpace_image_card (H : Finset (BitVec 16)) (g : ℕ) (hg : g < 11) :
    (H.image (orbitGenerator g)).card = H.card :=
  Finset.card_image_of_injective H (orbitGenerator_involutive g hg).injective

theorem nonzero_gen (g : ℕ) (hg : g < 11) (x : BitVec 16) (hx : x ≠ 0) :
    orbitGenerator g x ≠ 0 := by
  intro he
  apply hx
  have h := congrArg (orbitGenerator g) he
  rwa [orbitGenerator_involutive g hg,orbitGenerator_zero g hg] at h

/-- Transport the whole space to a representative, retaining every
element's orbit index. The decreasing parent distance proves termination. -/
theorem transport_xorSpace (H : Finset (BitVec 16)) (hH : XorSpace H)
    (v : BitVec 16) (hv : v ∈ H) :
    ∃ K : Finset (BitVec 16), XorSpace K ∧ K.card = H.card ∧
      orbitRepresentative (orbitIndex v) ∈ K ∧
      ∀ x ∈ K, ∃ y ∈ H, orbitIndex x = orbitIndex y ∧ (x = 0 ↔ y = 0) := by
  have aux : ∀ d : ℕ, ∀ (H : Finset (BitVec 16)) (v : BitVec 16),
      XorSpace H → v ∈ H → orbitDistance v = d →
      ∃ K : Finset (BitVec 16), XorSpace K ∧ K.card = H.card ∧
        orbitRepresentative (orbitIndex v) ∈ K ∧
        ∀ x ∈ K, ∃ y ∈ H, orbitIndex x = orbitIndex y ∧ (x = 0 ↔ y = 0) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro H v hH hv hd
      by_cases hz : d = 0
      · refine ⟨H,hH,rfl,?_,?_⟩
        · rw [← orbit_root v (hd.trans hz)]; exact hv
        · intro x hx; exact ⟨x,hx,rfl,Iff.rfl⟩
      · have hp := orbit_parent_facts v (by omega)
        let g := orbitParent v
        let H' := H.image (orbitGenerator g)
        let v' := orbitGenerator g v
        have hv' : v' ∈ H' := Finset.mem_image.mpr ⟨v,hv,rfl⟩
        have hd' : orbitDistance v' < d := by dsimp [v',g]; omega
        obtain ⟨K,hK,hcard,hrep,htrans⟩ := ih (orbitDistance v') hd' H' v'
          (xorSpace_image_gen H hH g hp.1) hv' rfl
        refine ⟨K,hK,hcard.trans (xorSpace_image_card H g hp.1),?_,?_⟩
        · simpa only [v',orbit_index_invariant g hp.1] using hrep
        · intro x hx
          obtain ⟨z,hz,hidx,hz0⟩ := htrans x hx
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          refine ⟨y,hy,hidx.trans (orbit_index_invariant g hp.1 y),hz0.trans ?_⟩
          constructor
          · intro he
            have hh := congrArg (orbitGenerator g) he
            rwa [orbitGenerator_involutive g hp.1,orbitGenerator_zero g hp.1] at hh
          · intro he; rw [he,orbitGenerator_zero g hp.1]
  exact aux (orbitDistance v) H v hH hv rfl

/-- Select the least orbit representative present in H, and transport H
to make that representative its minimum nonzero vector. This justifies
checking the six representatives rather than 6,126 arbitrary roots. -/
theorem tight_space_min_rep (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hcard : 2 ≤ H.card) (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x) :
    ∃ K : Finset (BitVec 16), ∃ i : ℕ, i ∈ tightIndices ∧
      XorSpace K ∧ K.card = H.card ∧
      (∀ x ∈ K, x ≠ 0 → isTightMask x) ∧
      orbitRepresentative i ∈ K ∧ orbitRepresentative i ≠ 0 ∧
      ∀ x ∈ K, x ≠ 0 → (orbitRepresentative i).toNat ≤ x.toNat := by
  classical
  have hc := Finset.card_erase_of_mem hH.1
  have hne : (H.erase 0).Nonempty := Finset.card_pos.mp (by omega)
  let S := (H.erase 0).image (fun x => (orbitRepresentative (orbitIndex x)).toNat)
  have hS : S.Nonempty := hne.image _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  have hv' := Finset.mem_erase.mp hv
  have hidx : orbitIndex v ∈ tightIndices := hT v hv'.2 hv'.1
  obtain ⟨K,hK,hKcard,hrep,htrans⟩ := transport_xorSpace H hH v hv'.2
  refine ⟨K,orbitIndex v,hidx,hK,hKcard,?_,hrep,?_,?_⟩
  · intro x hx hx0
    obtain ⟨y,hy,hxy,hy0⟩ := htrans x hx
    unfold isTightMask
    rw [hxy]
    exact hT y hy (fun hz => hx0 (hy0.mpr hz))
  · have hpos : ∀ i ∈ tightIndices, orbitRepresentative i ≠ 0 := by
      intro i hi
      simp [tightIndices] at hi
      rcases hi with h|h|h|h|h|h <;> subst i <;> decide
    exact hpos _ hidx
  · intro x hx hx0
    obtain ⟨y,hy,hxy,hy0⟩ := htrans x hx
    have hyn : y ≠ 0 := fun hz => hx0 (hy0.mpr hz)
    have hl : (orbitRepresentative (orbitIndex v)).toNat ≤
        (orbitRepresentative (orbitIndex y)).toNat := by
      rw [he]
      exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨hyn,hy⟩,rfl⟩)
    rw [← hxy] at hl
    exact hl.trans (orbit_rep_le x)

/- The six root checks are separated so the kernel's computation can be
measured and retried independently. They use only executable Lean
definitions and decide, never native_decide. -/

/-- Every XOR subspace of order at least 128 has a nonzero member
outside the tight orbit union. All six complete root covers are checked. -/
theorem tight_no_seven (H : Finset (BitVec 16)) (hH : XorSpace H)
    (hT : ∀ x ∈ H, x ≠ 0 → isTightMask x) : H.card < 128 := by
  by_contra! hcard
  obtain ⟨K,i,hi,hK,hKcard,hKT,hv,hv0,hmin⟩ :=
    tight_space_min_rep H hH (by omega) hT
  have hl : K.card < 128 := by
    simp [tightIndices] at hi
    rcases hi with h|h|h|h|h|h <;> subst i
    · exact tight_root_6_from_packed K hK hKT hv hv0 hmin
    · exact tight_root_9_from_packed K hK hKT hv hv0 hmin
    · exact tight_root_15_from_packed K hK hKT hv hv0 hmin
    · exact tight_root_19_from_packed K hK hKT hv hv0 hmin
    · exact tight_root_21_from_packed K hK hKT hv hv0 hmin
    · exact tight_root_29_from_packed K hK hKT hv hv0 hmin
  omega

end Nightfall.GEv6
