import VolumeII.Base
/-! Direct queries, indispensability and the capacity of a binary decision tree. -/
namespace VolumeII.Questions
open Finset
variable {I : Type} [DecidableEq I]
def flip (i : I) (s : Finset I) := if i ∈ s then s.erase i else insert i s

theorem twice (i : I) : Function.Involutive (flip i) := by
  intro s
  by_cases h : i ∈ s
  · simp [flip,h,insert_erase h]
  · simp [flip,h]

variable [Fintype I]

theorem half (i : I) (f : Finset I → ℕ) (h : ∀ s, f s + f (flip i s) = 1) :
    2 * ∑ s, f s = 2 ^ Fintype.card I := by
  have p : (∑ s, f (flip i s)) = ∑ s, f s :=
    Fintype.sum_equiv (Function.Involutive.toPerm _ (twice i)) _ _ (fun _ => rfl)
  rw [two_mul,←p]
  conv => lhs;lhs;rw [p]
  rw [←sum_add_distrib]
  simp [h,Fintype.card_finset]

theorem total [Nonempty I] :
    4 * (∑ s : Finset I, (s.card+1)/2) = (Fintype.card I + 1)*2^Fintype.card I := by
  have memberships (i : I) : 2 * (∑ s : Finset I, if i ∈ s then 1 else 0) = 2 ^ Fintype.card I := by
    apply half i
    intro s
    by_cases e : i ∈ s <;> simp [flip,e]
  have a : 2 * ∑ s : Finset I, s.card = Fintype.card I * 2 ^ Fintype.card I := by
    have b (s : Finset I) : s.card = ∑ i, if i ∈ s then 1 else 0 := by simp
    simp_rw [b]
    rw [sum_comm,mul_sum]
    simp_rw [memberships,sum_const,card_univ,smul_eq_mul]
  obtain ⟨i⟩ := ‹Nonempty I›
  have b : 2 * ∑ s : Finset I, s.card%2 = 2 ^ Fintype.card I := by
    apply half i
    intro s
    unfold flip
    split
    next e => have := card_erase_add_one e;omega
    next e => rw [card_insert_of_notMem e];omega
  have c : 2 * (∑ s : Finset I, (s.card+1)/2) =
      (∑ s : Finset I, s.card) + ∑ s : Finset I, s.card%2 := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun s _ => by omega
  rw [add_mul,one_mul]
  omega

def distinguishes {X : Type} (answer : I → X → Bool) (selected : Finset I) :=
  ∀ x y : X, (∀ i ∈ selected, answer i x = answer i y) → x = y

omit [Fintype I] [DecidableEq I] in
theorem forced {X : Type} (answer : I → X → Bool) (selected : Finset I)
    (h : distinguishes answer selected) (i : I) (x y : X)
    (ne : x ≠ y) (same : ∀ j, j ≠ i → answer j x = answer j y) : i ∈ selected := by
  by_contra e
  exact ne (h _ _ (fun j m => same _ (fun a => e (a ▸ m))))

inductive Tree {X : Type} (answer : I → X → Bool) : ℕ → Finset X → Prop
  | done (d s) (small : s.card ≤ 1) : Tree answer d s
  | branch (d s i) (no : Tree answer d (s.filter fun x => answer i x = false))
      (yes : Tree answer d (s.filter fun x => answer i x = true)) : Tree answer (d+1) s

omit [Fintype I] [DecidableEq I] in
theorem leaf_bound {X : Type} (answer : I → X → Bool) {n : ℕ} {s : Finset X}
    (tree : Tree answer n s) : s.card ≤ 2^n := by
  induction tree with
  | done d s h => exact h.trans (Nat.one_le_pow _ _ (by decide))
  | branch d s i _ _ a b =>
    have q := card_filter_add_card_filter_not (s:=s) (fun x => answer i x = true)
    simp only [Bool.not_eq_true] at q
    rw [pow_succ];omega
end VolumeII.Questions
