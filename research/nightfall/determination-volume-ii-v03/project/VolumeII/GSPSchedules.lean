import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Push

namespace GSP.Schedules
open Finset
variable {I T : Type} [DecidableEq I] [DecidableEq T]

/-- An installed label may have no calls. A repeated use at the same
phase has already been removed. -/
def sees (U E : Finset I) (P : I → Finset T) (F : Finset I) : Finset T :=
  ((E ∩ U) \ F).biUnion P
def survives (U : Finset I) (P : I → Finset T) (Q : Finset T) :=
  U.filter fun i => ¬ P i ⊆ Q
def covers (R : Finset I → Prop) (r : ℕ) (U : Finset I) :=
  ∀ E, R E → r ≤ (E ∩ U).card
def robust (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T) :=
  ∀ F : Finset I, F ⊆ U → F.card < r → ∀ E, R E → d ≤ (sees U E P F).card
def cost (U : Finset I) (P : I → Finset T) := ∑ i ∈ U, (P i).card

variable (R : Finset I → Prop) (r d : ℕ) (U : Finset I) (P : I → Finset T)

theorem avoids :
    robust R r d U P ↔ ∀ Q : Finset T, Q.card < d → covers R r (survives U P Q) := by
  constructor
  · intro h Q hQ E hE
    by_contra! hf
    let F := E ∩ survives U P Q
    have sub : F ⊆ U := inter_subset_right.trans (filter_subset _ _)
    have z : sees U E P F ⊆ Q := by
      intro t ht
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp ht
      obtain ⟨eu,hn⟩ := mem_sdiff.mp hi
      obtain ⟨e,u⟩ := mem_inter.mp eu
      by_contra nq
      exact hn (mem_inter.mpr ⟨e,mem_filter.mpr ⟨u,fun g => nq (g hp)⟩⟩)
    exact hQ.not_ge ((h F sub hf E hE).trans (card_le_card z))
  · intro h F _ hf E hE
    by_contra! z
    have sub : E ∩ survives U P (sees U E P F) ⊆ F := by
      intro i hi
      obtain ⟨he,hu⟩ := mem_inter.mp hi
      obtain ⟨u,n⟩ := mem_filter.mp hu
      by_contra nb
      apply n
      exact fun _ ht => mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_inter.mpr ⟨he,u⟩,nb⟩,ht⟩
    exact hf.not_ge ((h _ z E hE).trans (card_le_card sub))

theorem covers_more {U V : Finset I} (uv : U ⊆ V) (h : covers R r U) :
    covers R r V :=
  fun E e => (h E e).trans (card_le_card (inter_subset_inter (Subset.refl _) uv))

theorem install (hd : 0 < d) (h : robust R r d U P) : covers R r U :=
  covers_more R r (filter_subset _ U)
    ((avoids R r d U P).mp h ∅ (by simpa))

theorem all_phases (D : Finset T) (hc : covers R r U) (hD : d ≤ D.card) :
    robust R r d U (fun _ => D) := by
  apply (avoids ..).mpr
  intro Q hQ
  have b : ¬D ⊆ Q := fun e => hQ.not_ge (hD.trans (card_le_card e))
  simpa [survives,b]

theorem install_iff (hd : 0 < d) (D : Finset T) (hD : D.card = d) :
    covers R r U ↔ ∃ P : I → Finset T, robust R r d U P ∧ cost U P = U.card*d := by
  refine ⟨fun h => ⟨_, all_phases R r d U D h hD.ge, by simp [cost,hD]⟩,?_⟩
  rintro ⟨p,h,_⟩
  exact install R r d U p hd h

def forces (K : ℕ) := ∀ V, covers R r V → K ≤ V.card

theorem essential {K : ℕ} (hk : forces R r K) (hU : U.card ≤ K)
    (h : robust R r d U P) (i : I) (hi : i ∈ U) : d ≤ (P i).card := by
  by_contra! hn
  have e := hk _ ((avoids R r d U P).mp h (P i) hn)
  have heq := eq_of_subset_of_card_le (filter_subset _ U) (hU.trans e)
  have hi' : i ∈ survives U P (P i) := by unfold survives; rw [heq]; exact hi
  exact (mem_filter.mp hi').2 (Subset.refl _)

theorem multiply {K : ℕ} (hd : 0 < d) (hk : forces R r K) (hU : U.card ≤ K)
    (h : robust R r d U P) : K*d ≤ cost U P := by
  have h' := hk U (install R r d U P hd h)
  have bound : (∑ _i ∈ U,d) ≤ cost U P :=
    sum_le_sum (fun i hi => essential R r d U P hk hU h i hi)
  simpa [Nat.le_antisymm hU h'] using bound

/-- A row subsystem proves the call lower bound exactly when it proves the
installation lower bound. In particular the families of shortest proofs agree. -/
theorem same_proofs (K : ℕ) (hd : 0 < d) (D : Finset T) (hD : D.card = d) :
    forces R r K ↔ ∀ V, V.card ≤ K → ∀ p : I → Finset T,
        robust R r d V p → K*d ≤ cost V p := by
  refine ⟨fun h V v p hp => multiply R r d V p hd h v hp,?_⟩
  intro h V hv
  by_contra! hn
  obtain ⟨p,hp,eq⟩ := (install_iff R r d V hd D hD).mp hv
  have g := h V hn.le p hp
  rw [eq] at g
  exact (Nat.mul_lt_mul_of_pos_right hn hd).not_ge g

theorem row_witness (E : Finset I) :
    r ≤ (E ∩ U).card ↔ ∀ F : Finset I, F ⊆ U → F.card < r →
        (E ∩ (U \ F)).Nonempty := by
  constructor
  · intro h F _ f
    by_contra n
    have a : E ∩ U ⊆ F := by
      intro i hi
      by_contra nb
      exact n ⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,
        mem_sdiff.mpr ⟨(mem_inter.mp hi).2,nb⟩⟩⟩
    exact f.not_ge (h.trans (card_le_card a))
  · intro h
    by_contra! n
    obtain ⟨i,hi⟩ := h _ inter_subset_right n
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact (mem_sdiff.mp b).2 (mem_inter.mpr ⟨a,(mem_sdiff.mp b).1⟩)

theorem avoid_exact [Fintype T] (hd : 0 < d) (hd' : d ≤ Fintype.card T) :
    robust R r d U P ↔ ∀ Q : Finset T, Q.card = d-1 → covers R r (survives U P Q) := by
  rw [avoids]
  refine ⟨fun h Q he => h Q (by omega),?_⟩
  intro h Q hQ
  obtain ⟨Z,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ Q)
    (show Q.card ≤ d-1 by omega) (by rw [card_univ]; omega)
  refine covers_more R r ?_ (h Z eq)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,fun e => b (e.trans sub)⟩
end GSP.Schedules
