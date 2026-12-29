import VolumeII.Base
/-! Chapters 16, 17 and 24. All outputs at all prefixes are equivalent to
    final outputs over all finite words. Disabled and unavailable calls
    are represented by silent no-ops with a public clock. -/
namespace VolumeII.Plant
abbrev T := ZMod 3
abbrev J := ZMod 78
structure State where
  c : T
  s : J → T
  x : J → T
  y : J → T

def pack (c : T) (b x y : J → T) : State := ⟨c,fun j => b j + x j,x,y⟩
def physicalB (z : State) (j : J) := z.s j - z.x j

def tick (z : State) : State :=
  ⟨z.c+z.s 0,fun j => z.s (j+1),fun j => z.x j+z.y j,fun j => z.y j+z.c⟩

def rewind (z : State) : State :=
  let c := z.c-z.s (-1)
  let y := fun j => z.y j-c
  ⟨c,fun j => z.s (j-1),fun j => z.x j-y j,y⟩

def call (e : J → Bool) (z : State) : State :=
  ⟨z.c, fun j => if e j then z.s j + z.x j else z.s j,
    fun j => if e j then -z.x j else z.x j, z.y⟩

theorem trit (x : T) : x + x = -x := by
  have : (1 : T)+1 = -1 := by decide
  linear_combination x * this

theorem passive_B (z : State) (j : J) :
    physicalB (tick z) j = z.s (j+1) - z.x j - z.y j := by
  simp only [physicalB,tick]
  ring

theorem command_B (z : State) (e : J → Bool) : physicalB (call e z) = physicalB z := by
  funext j
  cases h : e j <;> simp [physicalB,call,h,add_assoc,trit,sub_eq_add_neg]

theorem reversible (z : State) : rewind (tick z) = z ∧ tick (rewind z) = z := by
  cases z
  simp [rewind,tick,sub_eq_add_neg,add_assoc]

theorem involution (z : State) (e : J → Bool) : call e (call e z) = z := by
  cases z
  simp only [call,State.mk.injEq]
  refine ⟨trivial,?_,?_,trivial⟩ <;> funext j <;> cases e j <;> simp

def row (t r : T) (z : State) (j : J) := z.x j + (r-t)*z.y j

theorem moving_row (z : State) (t r : T) (j : J) :
    row (t+1) r (tick z) j = row t r z j + (r-t-1)*z.c := by
  unfold row tick
  ring

theorem two_rows {a b x y u v : T} (ab : a ≠ b)
    (ha : x+a*y = u+a*v) (hb : x+b*y = u+b*v) : x = u ∧ y = v := by
  have e : (a-b)*(y-v) = 0 := by linear_combination ha - hb
  have nz : ∀ p q : T, p ≠ 0 → p*q = 0 → q = 0 := by decide
  have f := sub_eq_zero.mp (nz _ _ (sub_ne_zero.mpr ab) e)
  rw [f] at ha
  exact ⟨add_right_cancel ha,f⟩

variable {I : Type}
abbrev Menu (I : Type) := T → I → J → Bool

def observe (m : Menu I) (t : T) (z : State) : List (Option I) → T
  | [] => z.c
  | none :: w => observe m (t+1) (tick z) w
  | some i :: w => observe m t (call (m t i) z) w

def Same (m : Menu I) (t : T) (z w : State) :=
  ∀ word, observe m t z word = observe m t w word

def Visible (m : Menu I) (t : T) (z w : State) :=
  z.c = w.c ∧ z.s = w.s ∧
  ∀ r i j, m r i j = true → row t r z j = row t r w j

variable {m : Menu I} {t : T} {z w : State}

theorem Same.tickStep (h : Same m t z w) : Same m (t+1) (tick z) (tick w) :=
  fun u => h (none :: u)

theorem Same.command (h : Same m t z w) (i : I) :
    Same m t (call (m t i) z) (call (m t i) w) :=
  fun u => h (some i :: u)

theorem Same.center (h : Same m t z w) : z.c = w.c := h []

theorem Same.visit (h : Same m t z w) (n : ℕ) : z.s n = w.s n := by
  induction n generalizing t z w with
  | zero =>
    have a := h.tickStep.center
    simp only [tick,h.center] at a
    simpa using add_left_cancel a
  | succ k ih =>
    simpa [tick] using ih h.tickStep

theorem Same.sums (h : Same m t z w) : z.s = w.s := by
  funext j
  simpa using h.visit j.val

theorem Same.atPhase (h : Same m t z w) (n : ℕ) (i : I) (j : J)
    (hit : m (t+n) i j = true) : row t (t+n) z j = row t (t+n) w j := by
  induction n generalizing t z w with
  | zero =>
    simp at hit
    have a := congrFun (h.command i).sums j
    simpa [call,hit,h.sums,row] using a
  | succ n ih =>
    have ph : t + ((n+1 : ℕ) : T) = (t+1)+n := by push_cast; ring
    rw [ph] at hit ⊢
    have a := ih h.tickStep hit
    rw [moving_row,moving_row,h.center] at a
    exact add_right_cancel a

theorem Same.visible (h : Same m t z w) : Visible m t z w := by
  refine ⟨h.center,h.sums,?_⟩
  intro r i j hit
  have hr : t + ((r-t).val : T) = r := by simp
  rw [←hr] at hit ⊢
  exact h.atPhase _ i j hit

theorem Visible.tickStep (h : Visible m t z w) :
    Visible m (t+1) (tick z) (tick w) := by
  refine ⟨by simp [tick,h.1,h.2.1],by simp [tick,h.2.1],?_⟩
  intro r i j hit
  rw [moving_row,moving_row,h.1,h.2.2 r i j hit]

theorem Visible.command (h : Visible m t z w) (i : I) :
    Visible m t (call (m t i) z) (call (m t i) w) := by
  have same (j : J) (a : m t i j = true) : z.x j = w.x j := by
    simpa [row] using h.2.2 t i j a
  refine ⟨h.1,?_,?_⟩
  · funext j
    cases a : m t i j with
    | false => simp [call,a,h.2.1]
    | true => simp [call,a,h.2.1,same j a]
  · intro r k j hit
    have a := h.2.2 r k j hit
    cases b : m t i j with
    | false => simpa [row,call,b] using a
    | true =>
      simp only [row,same j b] at a
      simp [row,call,b,same j b,add_left_cancel a]

theorem continuation_iff : Same m t z w ↔ Visible m t z w := by
  refine ⟨Same.visible,?_⟩
  intro h word
  induction word generalizing z w t with
  | nil => exact h.1
  | cons a l ih =>
    cases a with
    | none => exact ih h.tickStep
    | some i => exact ih (h.command i)

end VolumeII.Plant
