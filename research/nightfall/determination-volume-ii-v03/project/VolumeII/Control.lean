import VolumeII.Base
import VolumeII.R4Damage
/-! Chapters 11–13 and 23. Guards, memory, and separate release conditions. -/
namespace VolumeII.Control
open Finset
variable {H I A X Y Z C : Type}

theorem guard (changed : H → I → Prop) (bad : H → Prop) (J : Finset I) :
    (∃ allow : (I → Prop) → Prop, allow (fun _ => False) ∧
       ∀ h, bad h → ¬allow (fun i => i ∈ J ∧ changed h i)) ↔
    ∀ h, bad h → ∃ i ∈ J, changed h i := by
  constructor
  · rintro ⟨allow,yes,no⟩ h b
    by_contra! n
    have e : (fun i => i ∈ J ∧ changed h i) = (fun _ => False) := by
      funext i; apply propext; exact iff_false_intro (fun a => n _ a.1 a.2)
    exact no h b (e.symm ▸ yes)
  · intro h
    refine ⟨fun f => ∀ i, ¬ f i,by simp,?_⟩
    intro u a ok
    obtain ⟨i,b,c⟩ := h u a
    exact ok i ⟨b,c⟩

theorem votes (o : I → H → Y) (ok : H → Prop) :
    (∃ allow : I → Y → Prop, ∀ x, ok x ↔ ∀ i, allow i (o i x)) ↔
    ∀ x, ¬ ok x → ∃ i, ∀ y, o i y = o i x → ¬ok y := by
  constructor
  · rintro ⟨f,h⟩ x n
    rw [h] at n
    push Not at n
    obtain ⟨i,a⟩ := n
    exact ⟨i, fun y e p => a (e ▸ (h y).mp p i)⟩
  · intro h
    refine ⟨fun i r => ∃ y, o i y = r ∧ ok y,fun x => ⟨fun a i => ⟨x,rfl,a⟩,?_⟩⟩
    intro accepted
    by_contra b
    obtain ⟨i,g⟩ := h x b
    obtain ⟨y,e,p⟩ := accepted i
    exact g _ e p

def conflict (o : I → X → Y) (t : I → X → Z) (x y : X) :=
  ∃ i, o i x = o i y ∧ t i x ≠ t i y

theorem journal [Nonempty Z] (o : I → X → Y) (t : I → X → Z) (j : X → C) :
    (∃ d : I → C × Y → Z, ∀ i x, d i (j x,o i x) = t i x) ↔
    ∀ x y, conflict o t x y → j x ≠ j y := by
  constructor
  · rintro ⟨d,h⟩ x y ⟨i,a,n⟩ e
    apply n
    rw [←h i x,←h i y,e,a]
  · intro h
    have f (i : I) : Determines (fun x => (j x,o i x)) (t i) := by
      intro x y eq
      exact by_contra fun n => h _ _ ⟨i,congrArg Prod.snd eq,n⟩ (congrArg Prod.fst eq)
    choose d hd using fun i => (decoder_iff _ _).mpr (f i)
    exact ⟨d,hd⟩

def run (step : A → X → X) (out : X → Y) (x : X) : List A → Y
  | [] => out x
  | a::u => run step out (step a x) u

theorem stable (step : A → X → X) (out : X → Y) (x y : X)
    (h : run step out x = run step out y) (a : A) :
    run step out (step a x) = run step out (step a y) :=
  funext fun w => congrFun h (a::w)

theorem minimal (step : A → X → X) (out : X → Y) (mem : X → C)
    (readable : Determines mem out) (update : ∀ a, Determines mem (mem ∘ step a)) :
    Determines mem (run step out) := by
  intro x y e
  funext w
  induction w generalizing x y with
  | nil => exact readable x y e
  | cons a w ih => exact ih _ _ (update a _ _ e)

/-- H is the space of nonempty information sets. Outcomes with no successors
are excluded by the transition predicate. -/
def win (safe : H → Prop) (legal : H → A → Prop) (next : H → A → H → Prop) :
    ℕ → H → Prop
  | 0 => safe
  | n+1 => fun h => win safe legal next n h ∧
      ∃ a, legal h a ∧ ∀ k, next h a k → win safe legal next n k

theorem winning_policy [Fintype A] (safe : H → Prop) (legal : H → A → Prop)
    (next : H → A → H → Prop) (h : H) :
    (∀ n, win safe legal next n h) ↔
    ∃ S : Set H, h ∈ S ∧ ∀ x ∈ S, safe x ∧ ∃ a, legal x a ∧ ∀ k, next x a k → k ∈ S := by
  classical
  constructor
  · intro good
    refine ⟨{x | ∀ n, win safe legal next n x},good,fun x hx => ⟨hx 0,?_⟩⟩
    by_contra! b
    have bound (a : A) : ∃ n, legal x a → ∃ k, next x a k ∧ ¬win safe legal next n k := by
      by_cases ha : legal x a
      · obtain ⟨k,t,u⟩ := b a ha
        change ¬ ∀ n, win safe legal next n k at u
        push Not at u
        obtain ⟨n,w⟩ := u
        exact ⟨n, fun _ => ⟨k,t,w⟩⟩
      · exact ⟨0,fun g => (ha g).elim⟩
    choose n hn using bound
    obtain ⟨_,a,hg,hk⟩ := hx (univ.sup n+1)
    obtain ⟨k,t,w⟩ := hn a hg
    have sub (i j : ℕ) (le : i ≤ j) :
        win safe legal next j k → win safe legal next i k := by
      induction le with
      | refl => exact id
      | step _ ih => exact fun v => ih v.1
    exact w (sub _ _ (le_sup (f:=n) (mem_univ a)) (hk k t))
  · rintro ⟨S,m,c⟩ n
    induction n generalizing h with
    | zero => exact (c h m).1
    | succ n ih =>
      obtain ⟨_,a,l,t⟩ := c h m
      exact ⟨ih _ m,a,l,fun k e => ih k (t k e)⟩

theorem knowledge_gap :
    (∀ x : Bool, ∃ a : Bool, a = x) ∧ ¬∃ a : Bool, ∀ x : Bool, a = x := by decide

theorem release [DecidableEq I] {Y : I → Type} (U : Finset I) (s t : ℕ)
    (reports : X → R4.LetterSet Y) (target : X → Z) (reason : Finset I → Prop)
    (ne : ∀ x i, (reports x i).Nonempty) :
    ((∀ x y, target x ≠ target y → ¬∃ r, R4.Accepted U s t (reports x) r ∧
      R4.Accepted U s t (reports y) r) ∧
      (∀ D ⊆ U, D.card ≤ s → reason (U \ D))) ↔
    ((∀ x y, target x ≠ target y → s+2*t < (R4.differences U (reports x) (reports y)).card) ∧
      (∀ D ⊆ U, ¬reason (U \ D) → s < D.card)) := by
  simp_rw [R4.commonWord U s t _ _ (ne _) (ne _)]
  constructor
  · exact fun h => ⟨fun x y n => by have := h.1 x y n;omega,
      fun d a b => Nat.lt_of_not_ge (fun e => b (h.2 d a e))⟩
  · exact fun h => ⟨fun x y n => by have := h.1 x y n;omega,
      fun d a b => by_contra (fun e => Nat.not_lt.mpr b (h.2 d a e))⟩
end VolumeII.Control
