import VolumeII.Certificates
import VolumeII.Questions
/-! The deadline lower bounds cover lists with repeated labels and equal call
times. A time slot is paid once per command. A pair of identical commands
at the same time can be removed without changing a single state. -/
namespace VolumeII.Commands
open Finset Parity Deadline Plant Arrival
abbrev Ticket := ℕ × Label
abbrev Script := List Ticket

def toggle (p : Ticket) (w : Plan) : Plan :=
  fun i => if i = p.2 then Questions.flip p.1 (w i) else w i
def normalize (l : Script) : Plan := l.foldr toggle (fun _ => ∅)
def paidCall (s : Mask) (t : ℕ) (p : Ticket) (j : J) :=
  decide (p.1 = t ∧ p.2 ∈ s ∧ p.2 ∈ Network.contacts j)
def actual (l : Script) (s : Mask) (t : ℕ) (z : State) :=
  l.foldl (fun u p => call (paidCall s t p) u) z

theorem charge_step (w : Plan) (p : Ticket) : paid (toggle p w) ≤ paid w + 1 := by
  unfold paid
  rw [←sum_erase_add _ _ (mem_univ p.2),←sum_erase_add univ (fun i => (w i).card) (mem_univ p.2)]
  have eq : ∑ i ∈ univ.erase p.2, (toggle p w i).card =
      ∑ i ∈ univ.erase p.2, (w i).card := by
    apply sum_congr rfl
    intro i h
    simp [toggle,(mem_erase.mp h).1]
  rw [eq]
  simp only [toggle,ite_true,Questions.flip]
  split
  · have := card_le_card (erase_subset p.1 (w p.2))
    omega
  · have := card_insert_le p.1 (w p.2)
    omega

theorem budget (l : Script) : paid (normalize l) ≤ l.length := by
  induction l with
  | nil => simp [normalize,paid]
  | cons p l ih => exact (charge_step (normalize l) p).trans (Nat.add_le_add_right ih 1)

theorem bit_flip (x : Bit) : x+1 = 0 ↔ x ≠ 0 := by revert x;decide

theorem step (p : Ticket) (w : Plan) (s : Mask) (t : ℕ) (j : J) :
    mask (toggle p w) s t j = (paidCall s t p j ^^ mask w s t j) := by
  have eq (i : Label) :
      coeff (toggle p w) (Network.contacts j) t i = coeff w (Network.contacts j) t i +
      if i = p.2 then (if p.1 = t ∧ i ∈ Network.contacts j then 1 else 0) else 0 := by
    by_cases a : i = p.2
    · subst i
      by_cases e : p.1 = t
      · subst t
        by_cases b : p.2 ∈ Network.contacts j <;> by_cases c : p.1 ∈ w p.2 <;>
          simp [coeff,toggle,Questions.flip,b,c,show (1:Bit) + 1 = 0 by decide]
      · by_cases c : p.1 ∈ w p.2 <;>
          simp [coeff,toggle,Questions.flip,c,e,Ne.symm e]
    · simp [coeff,toggle,a]
  unfold mask paidCall
  simp_rw [eq]
  rw [sum_add_distrib,sum_ite_eq']
  by_cases a : p.2 ∈ s <;> by_cases b : p.1 = t <;> by_cases c : p.2 ∈ Network.contacts j <;>
    simp [a,b,c,bit_flip,ne_eq]

theorem compose (a b : J → Bool) (z : State) :
    call b (call a z) = call (fun j => a j ^^ b j) z := by
  simp only [call,State.mk.injEq]
  refine ⟨trivial,?_,?_,trivial⟩ <;> funext j <;> by_cases ha : a j = true <;> by_cases hb : b j = true <;> simp_all

theorem normalized (l : Script) (s : Mask) (t : ℕ) (z : State) :
    actual l s t z = call (mask (normalize l) s t) z := by
  induction l generalizing z with
  | nil =>
    cases z
    simp [actual,mask,coeff,normalize,call]
  | cons p l ih =>
    change actual l s t (call (paidCall s t p) z) = _
    rw [ih,compose,show normalize (p::l) = toggle p (normalize l) from rfl,
      show mask (toggle p (normalize l)) s t = _ from funext (step p (normalize l) s t)]

theorem fixed (l : Script) (n : ℕ)
    (h : ∀ s : Mask, 4 ≤ s.card → lossless (mask (normalize l) s) n) :
    16 ≤ l.length ∧ 252 ≤ l.length+n := physical_fixed_lower n _ _ (budget l) h

theorem announced (l : Script) (n : ℕ) (s : Mask) (four : s.card = 4)
    (h : lossless (mask (normalize l) s) n) :
    8 ≤ l.length ∧ 234 ≤ n ∧ 242 ≤ l.length+n := announced_deadline four (budget l) h
end VolumeII.Commands
