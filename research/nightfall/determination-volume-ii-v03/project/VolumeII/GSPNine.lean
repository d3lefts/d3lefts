import VolumeII.GSPSchedules
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- In this file the digit 0 denotes switch 9. -/
namespace GSP.Nine
open Finset GSP.Schedules
abbrev Label := Fin 9
abbrev Phase := Fin 3
abbrev Menu := Finset Label
abbrev Plan := Label → Finset Phase
def A : Menu := {1,2,3,4,5}
def B : Menu := {1,2,6,7,8}
def row (E : Menu) : Prop := E = A ∨ E = B ∨
  ∃ t : Menu, t.card = 3 ∧ (A ∩ t).Nonempty ∧ (B ∩ t).Nonempty ∧ E = univ \ t
def ok (r : ℕ) (U : Menu) := r+3 ≤ U.card ∧ r ≤ (A ∩ U).card ∧ r ≤ (B ∩ U).card
instance (r : ℕ) (U : Menu) : Decidable (ok r U) := by unfold ok; infer_instance

theorem test (r : ℕ) (hr : 0 < r) (U : Menu) : covers row r U ↔ ok r U := by
  constructor
  · intro h
    have ha := h A (.inl rfl)
    have hb := h B (.inr (.inl rfl))
    obtain ⟨a,aa⟩ := card_pos.mp (hr.trans_le ha)
    obtain ⟨b,bb⟩ := card_pos.mp (hr.trans_le hb)
    have get (t : Menu) (ht : t.card = 3) (sub : ({a,b} : Menu) ⊆ t) : r ≤ (U \ t).card := by
      have hrow : row (univ \ t) := .inr (.inr ⟨t,ht,
        ⟨a,mem_inter.mpr ⟨(mem_inter.mp aa).1,sub (by simp)⟩⟩,
        ⟨b,mem_inter.mpr ⟨(mem_inter.mp bb).1,sub (by simp)⟩⟩,rfl⟩)
      have he : (univ \ t) ∩ U = U \ t := by ext; simp; tauto
      rw [← he]; exact h _ hrow
    have ab : ({a,b} : Menu) ⊆ U := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mem_inter.mp aa).2
      · exact (mem_inter.mp bb).2
    refine ⟨?_,ha,hb⟩
    by_cases h3 : 3 ≤ U.card
    · obtain ⟨t,at',tu,ht⟩ := exists_subsuperset_card_eq ab
        (by have := card_insert_le a ({b} : Menu); simp at this; omega) h3
      have hm := get t ht at'
      rw [card_sdiff_of_subset tu,ht] at hm
      omega
    · obtain ⟨t,ut,_,ht⟩ := exists_subsuperset_card_eq (subset_univ U)
        (show U.card ≤ 3 by omega) (by decide)
      have hm := get t ht (ab.trans ut)
      rw [sdiff_eq_empty_iff_subset.mpr ut,card_empty] at hm
      omega
  · rintro ⟨n,ha,hb⟩ E (rfl|rfl|⟨t,ht,_,_,rfl⟩)
    · exact ha
    · exact hb
    · have he : (univ \ t) ∩ U = U \ t := by ext; simp; tauto
      rw [he]; exact le_trans (show r ≤ U.card - t.card by omega) (le_card_sdiff t U)

def left (U : Menu) (P : Plan) (t : Phase) := survives U P {t}

theorem robust_iff (r : ℕ) (hr : 0 < r) (U : Menu) (P : Plan) :
    robust row r 2 U P ↔ ∀ t : Phase, ok r (left U P t) := by
  rw [avoid_exact row r 2 U P (by decide) (by decide)]
  simp only [show 2-1=1 by decide, Finset.card_eq_one]
  exact ⟨fun h t => (test r hr _).mp (h _ ⟨t,rfl⟩),
    by rintro h _ ⟨t,rfl⟩; exact (test r hr _).mpr (h t)⟩

def score (p : Finset Phase) (t : Phase) : ℕ := if p ⊆ {t} then 0 else 1

theorem count (U : Menu) (P : Plan) (t : Phase) :
    (left U P t).card = ∑ i ∈ U, score (P i) t := by
  simp only [left,survives,score,card_filter,ite_not]

theorem score_le (p : Finset Phase) :
    score p 0 + score p 1 + score p 2 ≤ 1+p.card ∧
    score p 0 + score p 1 + score p 2 ≤ 2*p.card := by
  revert p
  decide +kernel

def floorCost (r k : ℕ) := max (3*(r+3)-k) ((3*(r+3)+1)/2)
def fixed (r k : ℕ) := if r = 5 then 16 else floorCost r k
def informed (r k : ℕ) := max 6 (11+r-k)
def FixedWorks (r k b : ℕ) := ∃ (U : Menu) (P : Plan),
  U.card ≤ k ∧ robust row r 2 U P ∧ cost U P ≤ b
def InformedWorks (r k b : ℕ) := ∃ U : Menu, U.card ≤ k ∧
  ∀ F : Menu, F ⊆ U → F.card < r →
  ∃ P : Plan, robust row 1 2 (U \ F) P ∧ cost (U \ F) P ≤ b

theorem cost_lower (r : ℕ) (hr : 0 < r) (U : Menu) (P : Plan)
    (hp : robust row r 2 U P) : floorCost r U.card ≤ cost U P := by
  have z := (robust_iff r hr U P).mp hp
  let f := fun i => score (P i) 0 + score (P i) 1 + score (P i) 2
  have x : (∑ i ∈ U, f i) ≤ ∑ i ∈ U, (1+(P i).card) :=
    sum_le_sum (fun i _ => (score_le (P i)).1)
  have y : (∑ i ∈ U, f i) ≤ ∑ i ∈ U, 2*(P i).card :=
    sum_le_sum (fun i _ => (score_le (P i)).2)
  have hh : 3*(r+3) ≤ ∑ i ∈ U, f i := by
    simp only [f,sum_add_distrib,←count]
    have := (z 0).1
    have := (z 1).1
    have := (z 2).1
    omega
  rw [sum_add_distrib (s := U) (f := fun _ => 1) (g := fun i => (P i).card), sum_const] at x
  simp at x
  rw [←mul_sum] at y
  unfold floorCost cost
  omega

theorem five_forced (U : Menu) (P : Plan) (hp : robust row 5 2 U P) : 16 ≤ cost U P := by
  have hz (q : Phase) : A ∪ B ⊆ left U P q := by
    have ht := (robust_iff 5 (by decide) U P).mp hp q
    have ha := eq_of_subset_of_card_le (inter_subset_left (s₁:=A) (s₂:=left U P q))
      ((show A.card = 5 by decide).le.trans ht.2.1)
    have hb := eq_of_subset_of_card_le (inter_subset_left (s₁:=B) (s₂:=left U P q))
      ((show B.card = 5 by decide).le.trans ht.2.2)
    exact union_subset (by rw [←ha];exact inter_subset_right) (by rw [←hb];exact inter_subset_right)
  have eq (i) (hi : i ∈ A ∪ B) : 2 ≤ (P i).card := by
    by_contra! h
    obtain ⟨t,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ (P i))
      (show (P i).card ≤ 1 by omega) (by decide)
    obtain ⟨j,rfl⟩ := card_eq_one.mp he
    exact (mem_filter.mp (hz j hi)).2 ht
  have sub : A ∪ B ⊆ U := (hz 0).trans (filter_subset _ _)
  have hn : (∑ _i ∈ A ∪ B, 2 : ℕ) ≤ cost U P :=
    (sum_le_sum eq).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  simpa [show (A ∪ B).card = 8 by decide] using hn

theorem lower (r K b : ℕ) (hr : 0 < r) (hw : FixedWorks r K b) : fixed r K ≤ b := by
  obtain ⟨u,p,hk,hp,hb⟩ := hw
  unfold fixed
  split
  · subst r; exact (five_forced u p hp).trans hb
  · have hn := cost_lower r hr u p hp
    unfold floorCost at *
    omega

end GSP.Nine
