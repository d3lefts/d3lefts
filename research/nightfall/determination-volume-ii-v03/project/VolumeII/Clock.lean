import VolumeII.Commands
import Mathlib.Algebra.BigOperators.Intervals

/-! Single-call slots suffice for the upper witnesses. The lower bounds
continue to allow coincident calls and repeated labels. -/
namespace VolumeII.Clock
open Plant Arrival Packed Parity Commands Finset Deadline

def timed (n u : ℕ) : Script → Bool
  | [] => true
  | (t,_)::l => decide (u ≤ t) && decide (t < n) && timed n (t+1) l

def obeys (h : Pattern) (s : ℕ) (u : ℕ) (l : Script) : Prop :=
  ∀ t, u ≤ t → h t = mask (Commands.normalize l) (survivors s) t

theorem inactive {l : Script} {u n t : ℕ} (f : timed n u l) (lt : t < u)
    (s : Mask) (j : J) : mask (Commands.normalize l) s t j = false := by
  induction l generalizing u with
  | nil => simp [mask,coeff,Commands.normalize]
  | cons p l ih =>
    obtain ⟨a,i⟩ := p
    simp only [timed,Bool.and_eq_true,decide_eq_true_eq] at f
    rw [show Commands.normalize ((a,i)::l) = toggle (a,i) (Commands.normalize l) from rfl,step,
      ih f.2 (by omega)]
    simp [paidCall,show a ≠ t by omega]

theorem instructions {l : Script} {u n : ℕ} (f : timed n u l) :
    legalPlan n (Commands.normalize l) := by
  induction l generalizing u with
  | nil => simp [Commands.normalize,legalPlan]
  | cons p l ih =>
    obtain ⟨a,i⟩ := p
    simp only [timed,Bool.and_eq_true,decide_eq_true_eq] at f
    intro j t ht
    change t ∈ toggle (a,i) (Commands.normalize l) j at ht
    simp only [toggle,Questions.flip] at ht
    split at ht
    · split at ht
      · exact ih f.2 _ _ (mem_erase.mp ht).2
      · rcases mem_insert.mp ht with rfl|h
        · exact f.1.2
        · exact ih f.2 _ _ h
    · exact ih f.2 _ _ ht

theorem restricted {l : Script} {s : ℕ} (h : l.all fun p => s.testBit p.2.val) :
    ∀ i, i ∉ survivors s → Commands.normalize l i = ∅ := by
  intro i m
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ne : i ≠ p.2 := by
      intro e
      exact m (by simp [survivors,e,h.1])
    change toggle p (Commands.normalize l) i = ∅
    simp [toggle,ne,ih h.2]

variable {u n t s : ℕ} {h : Pattern} {i : Label} {l : Script}
theorem advance (f : timed n u ((t,i)::l)) (b : obeys h s u ((t,i)::l)) (j : J) :
    (∀ a, u ≤ a → a < t → h a j = false) ∧
    (h t j = true ↔ s.testBit i.val = true ∧ i ∈ Network.contacts j) ∧
    obeys h s (t+1) l := by
  simp only [timed,Bool.and_eq_true,decide_eq_true_eq] at f
  have z (a : ℕ) (ha : u ≤ a) (k : J) :
      h a k = (paidCall (survivors s) a (t,i) k ^^ mask (Commands.normalize l) (survivors s) a k) := by
    rw [b a ha];exact step _ _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro a l' r
    rw [z a l',inactive f.2 (by omega)]
    simp [paidCall,show t ≠ a by omega]
  · rw [z t f.1.1,inactive f.2 (by omega)]
    simp [paidCall,survivors]
  · intro a l'
    funext k
    rw [z a (by omega)]
    simp [paidCall,show t ≠ a by omega]

theorem drift (v : Input) (j : J) (ut : u ≤ t)
    (no : ∀ a, u ≤ a → a < t → h a j = false) :
    homogeneous h v j t = homogeneous h v j u + ((t-u : ℕ):T)*(v j).2 := by
  induction t,ut using Nat.le_induction with
  | base => simp
  | succ t le ih =>
    rw [homogeneous,no t le (by omega),ih (by intros;apply no <;> omega),
      show t+1-u = t-u+1 by omega,Nat.cast_add,Nat.cast_one]
    simp only [Bool.false_eq_true,ite_false];ring

theorem isolate (v : Input) (j : J) (f : ℕ → T) (ut : u ≤ t) (tn : t < n)
    (no : ∀ a, u ≤ a → a < t → h a j = false) :
    (∑ a ∈ Ico u n, f a * impulse h v a j) =
    f t * impulse h v t j + ∑ a ∈ Ico (t+1) n, f a * impulse h v a j := by
  rw [← sum_Ico_consecutive _ (show u ≤ t+1 by omega) tn,sum_Ico_succ_top ut]
  have zero : (∑ a ∈ Ico u t, f a * impulse h v a j) = 0 := by
    apply sum_eq_zero
    intro a m
    simp [impulse,no a (mem_Ico.mp m).1 (mem_Ico.mp m).2]
  rw [zero,zero_add]

end VolumeII.Clock
