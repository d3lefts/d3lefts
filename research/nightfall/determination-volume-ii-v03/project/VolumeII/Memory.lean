import VolumeII.Plant
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
/-! Exact cardinalities with arbitrary encoders. A memory state can always
be advanced by choosing a representative of its class at the public time. -/
noncomputable section
namespace VolumeII.Plant
open Finset
open scoped Classical
abbrev Profile := J → Finset T
def forms (t : T) (R : Finset T) (xy : T × T) (r : R) := xy.1 + (r.val-t)*xy.2
abbrev Local (t : T) (R : Finset T) := ↥(Set.range (forms t R))
abbrev Mem (t : T) (P : Profile) := T × (J → T) × ((j : J) → Local t (P j))

theorem local_card (t : T) (R : Finset T) :
    Fintype.card (Local t R) = 3 ^ min 2 R.card := by
  by_cases h : 1 < R.card
  · obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp h
    have hi : Function.Injective (forms t R) := by
      intro x y eq
      exact Prod.ext_iff.mpr (two_rows (show a-t ≠ b-t from fun q => n (sub_left_inj.mp q))
        (congrFun eq ⟨a,ha⟩) (congrFun eq ⟨b,hb⟩))
    rw [← Fintype.card_congr (Equiv.ofInjective _ hi),min_eq_left h]
    simp [T,ZMod.card]
  · have upper : Fintype.card (Local t R) ≤ 3 ^ R.card := by
      have a := Fintype.card_le_of_injective (fun r : Local t R => r.val) Subtype.val_injective
      simpa [Fintype.card_fun,T,ZMod.card] using a
    rw [min_eq_right (by omega : R.card ≤ 2)]
    refine le_antisymm upper ?_
    by_cases z : R.card = 0
    · let : Nonempty (Local t R) := ⟨Set.rangeFactorization _ (0,0)⟩
      rw [z,pow_zero]
      exact Fintype.card_pos
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
    let f : T → Local t R := fun x => Set.rangeFactorization (forms t R) (x,0)
    have inj : Function.Injective f := by
      intro x y e
      simpa [f,forms,Set.rangeFactorization] using congrFun (congrArg Subtype.val e) ⟨a,ha⟩
    rw [show R.card = 1 by omega,pow_one]
    simpa only [T,ZMod.card] using Fintype.card_le_of_injective _ inj

def dim (P : Profile) := 79 + ∑ j, min 2 (P j).card

theorem memory_count (t : T) (P : Profile) : Fintype.card (Mem t P) = 3 ^ dim P := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
  simp_rw [local_card]
  rw [prod_pow_eq_pow_sum,dim,pow_add,← mul_assoc]
  simp [J,T,ZMod.card]

def code (t : T) (P : Profile) (z : State) : Mem t P :=
  (z.c,z.s,fun j => Set.rangeFactorization _ (z.x j,z.y j))

theorem onto (t : T) (P : Profile) : Function.Surjective (code t P) := by
  rintro ⟨c,s,v⟩
  choose f hf using fun j => (v j).property
  refine ⟨⟨c,s,fun j => (f j).1,fun j => (f j).2⟩,?_⟩
  exact Prod.ext rfl (Prod.ext rfl (funext fun j => Subtype.ext (hf j)))

variable {I : Type}
def Realizes (m : Menu I) (P : Profile) := ∀ j r, r ∈ P j ↔ ∃ i, m r i j = true

variable {m : Menu I} {P : Profile}

theorem kernel (hp : Realizes m P) (t : T) (z w : State) :
    code t P z = code t P w ↔ Same m t z w := by
  rw [continuation_iff]
  constructor
  · intro h
    obtain ⟨hc,hv⟩ := Prod.ext_iff.mp h
    obtain ⟨hs,hr⟩ := Prod.ext_iff.mp hv
    refine ⟨hc,hs,?_⟩
    intro r i j hit
    exact congrFun (congrArg Subtype.val (congrFun hr j)) ⟨r,(hp j r).mpr ⟨i,hit⟩⟩
  · rintro ⟨hc,hs,hr⟩
    refine Prod.ext hc (Prod.ext hs (funext fun j => Subtype.ext (funext ?_)))
    rintro ⟨r,a⟩
    obtain ⟨i,h⟩ := (hp j r).mp a
    exact hr r i j h

def Fits (m : Menu I) (n : ℕ) := ∃ enc : State → (Fin n → T),
  ∀ z w, enc z = enc w → Same m 0 z w

theorem capacity (hp : Realizes m P) (n : ℕ) : Fits m n ↔ dim P ≤ n := by
  have count : Fintype.card (Fin n → T) = 3^n := by simp [T,ZMod.card]
  constructor
  · rintro ⟨enc,H⟩
    have h := minimum_symbols enc _ (onto 0 P) (fun z w e => (kernel hp _ z w).mpr (H _ _ e))
    rw [memory_count,count] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h
  · intro hn
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Mem 0 P) ≤ Fintype.card (Fin n → T) by
        rw [memory_count,count]; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr hn)
    exact ⟨f ∘ code 0 P,fun z w e => (kernel hp 0 z w).mp (f.injective e)⟩

theorem updates (hp : Realizes m P) (t : T) :
    (∃ u : Mem t P → Mem (t+1) P, ∀ z, u (code t P z) = code (t+1) P (tick z)) ∧
    (∀ i, ∃ u : Mem t P → Mem t P, ∀ z, u (code t P z) = code t P (call (m t i) z)) := by
  constructor
  · refine ⟨fun a => code (t+1) P (tick ((onto t P a).choose)), fun z => ?_⟩
    exact (kernel hp _ _ _).mpr ((kernel hp _ _ _).mp (onto t P (code t P z)).choose_spec).tickStep
  · intro i
    refine ⟨fun a => code t P (call (m t i) ((onto t P a).choose)), fun z => ?_⟩
    exact (kernel hp _ _ _).mpr (((kernel hp _ _ _).mp (onto t P (code t P z)).choose_spec).command i)

def repair (b : J) (R : Finset T) : Profile := fun j => if j = b then R else univ

theorem theorem24_1 (b : J) (R : Finset T) (hp : Realizes m (repair b R)) (n : ℕ) :
    Fits m n ↔ 233 + min 2 R.card ≤ n := by
  rw [capacity hp,dim,← sum_erase_add _ _ (mem_univ b)]
  have h : (∑ j ∈ univ.erase b, min 2 ((repair b R) j).card) = 154 := by
    rw [sum_congr rfl (g := fun _ => 2) (fun j hj => ?_)]
    · simp [card_erase_of_mem,J,ZMod.card]
    · simp [repair,(mem_erase.mp hj).1,T,ZMod.card]
  rw [h]
  simp only [repair,ite_true]
  omega

theorem old_menu (H : Finset J)
    (hp : Realizes m (fun j => if j ∈ H then univ else ∅)) (n : ℕ) :
    Fits m n ↔ 79 + 2 * H.card ≤ n := by
  rw [capacity hp,dim]
  have h (j : J) : min 2 (if j ∈ H then (univ : Finset T) else ∅).card =
      if j ∈ H then 2 else 0 := by split <;> simp [T,ZMod.card]
  simp_rw [h]
  simp [mul_comm]
end VolumeII.Plant
