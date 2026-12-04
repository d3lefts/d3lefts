import GEOrbitAllChecks

/-! End-to-end rank realization: the 30 orbit labels become an actual
rank-ball theorem once the all-mask local witness is kernel checked.
Each physical orbit generator is proved linear and involutive; its
preservation of all 81 decomposable tensors is checked exhaustively. -/
namespace Nightfall.GEv6
open Finset

theorem bv_and_xor_distrib {n : ℕ} (x y m : BitVec n) :
    (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> decide

theorem orbitGenerator_xor (g : ℕ) (hg : g < 11) (x y : BitVec 16) :
    orbitGenerator g (x ^^^ y) = orbitGenerator g x ^^^ orbitGenerator g y := by
  suffices ∀ j : Fin 11, orbitGenerator j.val (x ^^^ y) =
      orbitGenerator j.val x ^^^ orbitGenerator j.val y by exact this ⟨g, hg⟩
  intro j
  fin_cases j <;> simp only [orbitGenerator, bv_and_xor_distrib,
    BitVec.shiftLeft_xor_distrib, BitVec.ushiftRight_xor_distrib] <;> ac_rfl

theorem orbitGenerator_zero (g : ℕ) (hg : g < 11) : orbitGenerator g 0 = 0 := by
  have h := orbitGenerator_xor g hg 0 0
  simpa using h

/-- Each generator is its own inverse (including binary shears). This
proof works on symbolic input bits, not a check of only sample inputs. -/
theorem orbitGenerator_involutive (g : ℕ) (hg : g < 11) :
    Function.Involutive (orbitGenerator g) := by
  intro x
  suffices ∀ (j : Fin 11) (k : Fin 16),
      (orbitGenerator j.val (orbitGenerator j.val x)).getLsbD k.val = x.getLsbD k.val by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    exact this ⟨g, hg⟩ ⟨i, hi⟩
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [orbitGenerator, Bool.xor_assoc]

def purePreservationCheck : Bool :=
  (List.range 11).all fun g =>
    (List.range 81).all fun j =>
      decide (orbitGenerator g (BitVec.ofNat 16 (pureMask j)) ∈ pureBV)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pure_preservation_checked : purePreservationCheck = true := by decide

theorem orbitGenerator_pure (g : ℕ) (hg : g < 11) (p : BitVec 16)
    (hp : p ∈ pureBV) : orbitGenerator g p ∈ pureBV := by
  unfold pureBV pureMasks at hp
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
  have hg' := List.mem_range.mpr hg
  have hj' := List.mem_range.mpr (Finset.mem_range.mp hj)
  have h := pure_preservation_checked
  unfold purePreservationCheck at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h g hg') j hj'
  exact of_decide_eq_true h'

theorem orbit_index_bound (x : BitVec 16) : orbitIndex x < 30 := by
  have h := orbit_all_masks x
  simp only [orbitLocalCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem orbit_rep_le (x : BitVec 16) :
    (orbitRepresentative (orbitIndex x)).toNat ≤ x.toNat := by
  have h := orbit_all_masks x
  simp only [orbitLocalCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem orbit_root (x : BitVec 16) (hd : orbitDistance x = 0) :
    x = orbitRepresentative (orbitIndex x) := by
  have h := orbit_all_masks x
  simp only [orbitLocalCheck, hd, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem orbit_parent_facts (x : BitVec 16) (hd : 0 < orbitDistance x) :
    orbitParent x < 11 ∧
      orbitIndex (orbitGenerator (orbitParent x) x) = orbitIndex x ∧
      orbitDistance (orbitGenerator (orbitParent x) x) < orbitDistance x := by
  have h := orbit_all_masks x
  have hn : orbitDistance x ≠ 0 := by omega
  simp only [orbitLocalCheck, hn, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem orbit_index_invariant (g : ℕ) (hg : g < 11) (x : BitVec 16) :
    orbitIndex (orbitGenerator g x) = orbitIndex x := by
  have h := orbit_all_masks x
  simp only [orbitLocalCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : (List.range 11).all (fun j =>
      decide (orbitIndex (orbitGenerator j x) = orbitIndex x)) = true := by tauto
  exact of_decide_eq_true (List.all_eq_true.mp h' g (List.mem_range.mpr hg))

theorem maskRank_invariant (g : ℕ) (hg : g < 11) (x : BitVec 16) :
    maskRank (orbitGenerator g x) = maskRank x := by
  unfold maskRank
  rw [orbit_index_invariant g hg]

theorem representative_step (i : ℕ) (hi : i < 30) (p : BitVec 16)
    (hp : p ∈ pureBV) :
    maskRank (orbitRepresentative i ^^^ p) ≤ orbitRank i + 1 := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
  have h := List.all_eq_true.mp representative_step_checks i (List.mem_range.mpr hi)
  unfold repStepCheck at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (Finset.mem_range.mp hj)))

theorem representative_predecessor (i : ℕ) (hi : i < 30) (hr : 0 < orbitRank i) :
    ∃ p ∈ pureBV, maskRank (orbitRepresentative i ^^^ p) < orbitRank i := by
  have h := List.all_eq_true.mp representative_predecessor_checks i (List.mem_range.mpr hi)
  unfold repPrevCheck at h
  rw [if_neg (by omega)] at h
  obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp h
  refine ⟨BitVec.ofNat 16 (pureMask j), ?_, of_decide_eq_true hj'⟩
  exact Finset.mem_image.mpr ⟨pureMask j,Finset.mem_image.mpr
    ⟨j,Finset.mem_range.mpr (List.mem_range.mp hj),rfl⟩,rfl⟩

theorem representative_index (i : Fin 30) :
    orbitIndex (orbitRepresentative i.val) = i.val := by
  fin_cases i <;> decide

theorem rank_zero_index (i : Fin 30) : orbitRank i.val = 0 → i.val = 0 := by
  fin_cases i <;> decide

theorem maskRank_zero (x : BitVec 16) (h : maskRank x = 0) : x = 0 := by
  have hi : orbitIndex x = 0 := rank_zero_index ⟨orbitIndex x, orbit_index_bound x⟩ h
  have ht := orbit_parent_transport orbitIndex orbitDistance orbitParent orbitRepresentative
    orbitGenerator orbit_root orbit_parent_facts (fun y => y = 0) (by
      intro g hg y
      constructor
      · intro h; rw [h, orbitGenerator_zero g hg]
      · intro h
        have he := congrArg (orbitGenerator g) h
        rwa [orbitGenerator_involutive g hg y, orbitGenerator_zero g hg] at he) x
  apply ht.mpr
  rw [hi]
  decide

theorem maskRank_step (x p : BitVec 16) (hp : p ∈ pureBV) :
    maskRank (x ^^^ p) ≤ maskRank x + 1 := by
  let P : BitVec 16 → Prop := fun x =>
    ∀ p ∈ pureBV, maskRank (x ^^^ p) ≤ maskRank x + 1
  have hmap (g : ℕ) (hg : g < 11) (x : BitVec 16) (hx : P x) : P (orbitGenerator g x) := by
    intro p hp
    calc
      _ = maskRank (orbitGenerator g (x ^^^ orbitGenerator g p)) := by
        rw [orbitGenerator_xor g hg, orbitGenerator_involutive g hg p]
      _ = maskRank (x ^^^ orbitGenerator g p) := maskRank_invariant g hg _
      _ ≤ maskRank x + 1 := hx _ (orbitGenerator_pure g hg p hp)
      _ = _ := by rw [maskRank_invariant g hg]
  have hP : ∀ g < 11, ∀ x, P x ↔ P (orbitGenerator g x) := by
    intro g hg x
    constructor
    · exact hmap g hg x
    · intro h
      have h' := hmap g hg (orbitGenerator g x) h
      rwa [orbitGenerator_involutive g hg x] at h'
  have ht := orbit_parent_transport orbitIndex orbitDistance orbitParent orbitRepresentative
    orbitGenerator orbit_root orbit_parent_facts P hP x
  have hrep : P (orbitRepresentative (orbitIndex x)) := by
    intro p hp
    have h := representative_step (orbitIndex x) (orbit_index_bound x) p hp
    unfold maskRank at *
    have he := representative_index ⟨orbitIndex x, orbit_index_bound x⟩
    change orbitIndex (orbitRepresentative (orbitIndex x)) = orbitIndex x at he
    rw [he]
    exact h
  exact ht.mpr hrep p hp

theorem maskRank_predecessor (x : BitVec 16) (hx : 0 < maskRank x) :
    ∃ p ∈ pureBV, maskRank (x ^^^ p) < maskRank x := by
  let P : BitVec 16 → Prop := fun x =>
    0 < maskRank x → ∃ p ∈ pureBV, maskRank (x ^^^ p) < maskRank x
  have hmap (g : ℕ) (hg : g < 11) (x : BitVec 16) (h : P x) : P (orbitGenerator g x) := by
    intro hr
    rw [maskRank_invariant g hg] at hr
    obtain ⟨p,hp,hlt⟩ := h hr
    refine ⟨orbitGenerator g p,orbitGenerator_pure g hg p hp,?_⟩
    rw [← orbitGenerator_xor g hg, maskRank_invariant g hg, maskRank_invariant g hg]
    exact hlt
  have hP : ∀ g < 11, ∀ x, P x ↔ P (orbitGenerator g x) := by
    intro g hg x
    constructor
    · exact hmap g hg x
    · intro h
      have h' := hmap g hg (orbitGenerator g x) h
      rwa [orbitGenerator_involutive g hg x] at h'
  have ht := orbit_parent_transport orbitIndex orbitDistance orbitParent orbitRepresentative
    orbitGenerator orbit_root orbit_parent_facts P hP x
  have hrep : P (orbitRepresentative (orbitIndex x)) := by
    intro hr
    have he := representative_index ⟨orbitIndex x, orbit_index_bound x⟩
    change orbitIndex (orbitRepresentative (orbitIndex x)) = orbitIndex x at he
    unfold maskRank at hr ⊢
    rw [he] at hr ⊢
    exact representative_predecessor (orbitIndex x) (orbit_index_bound x) hr
  exact ht.mpr hrep hx

/-- Actual rank of every order-four binary tensor, expressed without
an assumed rank-table oracle. All certificate hypotheses have named
kernel checkers in the import closure. -/
theorem order_four_rank_realization (k : ℕ) (x : BitVec 16) :
    x ∈ bvRankBall pureBV k ↔ maskRank x ≤ k := by
  rw [bv_rankBall_iff_reach]
  exact rank_certificate_exact pureBV maskRank (by decide)
    maskRank_zero maskRank_step maskRank_predecessor k x

end Nightfall.GEv6
