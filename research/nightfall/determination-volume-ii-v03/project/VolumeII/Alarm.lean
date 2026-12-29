import VolumeII.Service
/-! Expected read cost, as unnormalized path length under integer world weights. -/
namespace VolumeII.Alarm
abbrev World := Bool × Bool × Bool × Bool
abbrev Pool := List World
def worlds (fault : Bool) : Pool := do
  let p ← [false,true]
  let a ← [false,true]
  let b ← [false,true]
  let bad ← if fault then [false,true] else [false]
  return (p,a,b,bad)
def value (w : World) := w.1 && (w.2.1 || w.2.2.1)
def test (i : ℕ) (w : World) :=
  match i with
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | _ => (w.2.1 || w.2.2.1) && !w.2.2.2
def mass (l : Pool) := (l.map fun w => if w.2.2.2 then 1 else 19).sum
def done (l : Pool) := l.all value || l.all fun w => !(value w)
def child (l : Pool) (i : ℕ) (a : Bool) := l.filter fun w => test i w == a
def cost (m : ℕ) : ℕ → Pool → ℕ
  | 0,l => if done l then 0 else 10000
  | n+1,l => if done l then 0 else
    ((List.range m).map fun i => mass l + cost m n (child l i false) +
      cost m n (child l i true)).foldr min 10000

inductive Tree (m : ℕ) : ℕ → Pool → ℕ → Prop
  | leaf (l n) (h : done l) : Tree m n l 0
  | node (l n i a b) (hi : i < m) (left : Tree m n (child l i false) a)
      (right : Tree m n (child l i true) b) : Tree m (n+1) l (mass l + a + b)

theorem fold (l : List ℕ) (r : ℕ) (k : r < 10000) :
    l.foldr min 10000 ≤ r ↔ ∃ a ∈ l, a ≤ r := by
  induction l with
  | nil => simp [not_le.mpr k]
  | cons a l ih => simp [min_le_iff,ih]

theorem exact_cost (m n : ℕ) (l : Pool) (r : ℕ) (k : r < 10000) :
    cost m n l ≤ r ↔ ∃ a ≤ r, Tree m n l a := by
  induction n generalizing l r with
  | zero =>
    rw [cost]
    split
    next t => exact iff_of_true (Nat.zero_le _) ⟨0,Nat.zero_le _,.leaf _ _ t⟩
    next t =>
      refine iff_of_false (not_le.mpr k) ?_
      rintro ⟨a,_,h⟩
      cases h with | leaf _ _ q => exact t q
  | succ n ih =>
    rw [cost]
    split
    next t => exact iff_of_true (Nat.zero_le _) ⟨0,Nat.zero_le _,.leaf _ _ t⟩
    next t =>
      rw [fold _ _ k]
      constructor
      · rintro ⟨_,a,h⟩
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
        obtain ⟨a,u,ta⟩ := (ih (child l i false) (cost m n (child l i false)) (by omega)).mp le_rfl
        obtain ⟨b,v,tb⟩ := (ih (child l i true) (cost m n (child l i true)) (by omega)).mp le_rfl
        exact ⟨_,show mass l+a+b ≤ r by omega,.node _ _ _ _ _ (List.mem_range.mp hi) ta tb⟩
      · rintro ⟨a,h,e⟩
        cases e with
        | leaf _ _ q => exact (t q).elim
        | node _ _ i a b p u v =>
          have x := (ih _ a (by omega)).mpr ⟨_,le_rfl,u⟩
          have y := (ih _ b (by omega)).mpr ⟨_,le_rfl,v⟩
          exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr p,rfl⟩,by omega⟩

set_option maxHeartbeats 3000000
theorem optima :
    4*cost 3 3 (worlds false) = 7*mass (worlds false) ∧
    2*cost 4 4 (worlds false) = 3*mass (worlds false) ∧
    4*cost 4 4 (worlds true) = 7*mass (worlds true) := by decide +kernel

open Finset
def FixedOutside (l : Pool) (m : ℕ) (U : Finset ℕ) :=
  ∀ i < m, i ∉ U → ∃ z, ∀ w ∈ l, test i w = z

theorem prune {m n a : ℕ} {l : Pool} (tree : Tree m n l a)
    (U : Finset ℕ) (invariant : FixedOutside l m U) :
    ∃ b ≤ a, Tree m U.card l b := by
  induction tree generalizing U with
  | leaf l n h => exact ⟨0,le_rfl,.leaf _ _ h⟩
  | node l n i a b hi _ _ left right =>
    by_cases z : i ∈ U
    · have down (c) : FixedOutside (child l i c) m (U.erase i) := by
        intro j hj g
        by_cases h : j = i
        · subst j
          exact ⟨c, fun _ x => beq_iff_eq.mp (List.mem_filter.mp x).2⟩
        · obtain ⟨d,k⟩ := invariant _ hj (fun q => g (mem_erase.mpr ⟨h,q⟩))
          exact ⟨d,fun w x => k w (List.mem_filter.mp x).1⟩
      obtain ⟨p,le,f⟩ := left _ (down false)
      obtain ⟨q,lt,g⟩ := right _ (down true)
      have r : U.card = (U.erase i).card+1 := (card_erase_add_one z).symm
      rw [r]
      exact ⟨mass l + p + q,by omega,.node _ _ _ _ _ hi f g⟩
    · obtain ⟨c,g⟩ := invariant _ hi z
      have e : child l i c = l := List.filter_eq_self.mpr (fun w h => beq_iff_eq.mpr (g w h))
      cases c
      · rw [e] at left
        obtain ⟨p,le,f⟩ := left U invariant
        exact ⟨p,by omega,f⟩
      · rw [e] at right
        obtain ⟨p,le,f⟩ := right U invariant
        exact ⟨p,by omega,f⟩

theorem optimum (m : ℕ) (l : Pool) (h : cost m m l < 10000) :
    IsLeast {a | ∃ n, Tree m n l a} (cost m m l) := by
  have lb (a : ℕ) (g : ∃ n, Tree m n l a) : cost m m l ≤ a := by
    obtain ⟨_,t⟩ := g
    obtain ⟨c,d,f⟩ := prune t (range m) (fun _ h z => (z (mem_range.mpr h)).elim)
    rw [card_range] at f
    by_cases v : a < 10000
    · exact (exact_cost _ _ _ _ v).mpr ⟨_,d,f⟩
    · omega
  obtain ⟨_,u,e⟩ := (exact_cost m m l _ h).mp le_rfl
  exact ⟨⟨m, (le_antisymm u (lb _ ⟨_,e⟩)) ▸ e⟩, fun a ha => lb _ ha⟩
end VolumeII.Alarm
