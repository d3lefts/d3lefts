import VolumeII.Stationary
import Mathlib.Tactic.Abel
import VolumeII.Feedback
/-! Chapter 18. Direct reduction of the clocked physical plant to the
156-column arrival operator. A simultaneous burst enters by its net mask. -/
namespace VolumeII.Arrival
open Finset Plant Deadline
abbrev Pattern := ℕ → J → Bool

def run (h : Pattern) (z : State) : ℕ → State
  | 0 => z
  | n+1 => tick (call (h n) (run h z n))

def post (h : Pattern) (z : State) (t : ℕ) := call (h t) (run h z t)
def emit (h : Pattern) (z : State) (t : ℕ) := (post h z t).s 0
def readout (h : Pattern) (z : State) (t : ℕ) := (run h z t).c
def inject (h : Pattern) (z : State) (t : ℕ) (j : J) :=
  if h t j then (run h z t).x j else 0

theorem emission (h : Pattern) (z : State) (q : ℕ) :
    readout h z (q+1) = readout h z q + emit h z q := rfl

theorem post_eq (h : Pattern) (z : State) (t : ℕ) (j : J) :
    (post h z t).s j = (run h z t).s j + inject h z t j := by
  cases p : h t j <;> simp [post,call,inject,p]

def sumTo (f : ℕ → J → T) (q k : ℕ) :=
  ∑ j ∈ range k, f (q-j) (j : J)

theorem travel (h : Pattern) (z : State) (q k : ℕ) (l : k ≤ q) :
    emit h z q = (post h z (q-k)).s (k:J) + sumTo (inject h z) q k := by
  induction k with
  | zero => simp [sumTo,emit]
  | succ k ih =>
    have a : q-k = (q-(k+1))+1 := by omega
    have r : (run h z (q-k)).s k = (post h z (q-(k+1))).s ((k+1:ℕ):J) := by
      rw [a,Nat.cast_succ]; rfl
    rw [ih (by omega),post_eq,r]
    unfold sumTo
    rw [sum_range_succ]
    abel

def width (q : ℕ) := min 78 (q+1)
def echo (h : Pattern) (z : State) (q : ℕ) :=
  if q < 78 then z.s q else emit h z (q-78)

theorem rotation_identity (h : Pattern) (z : State) (q : ℕ) :
    emit h z q = echo h z q + sumTo (inject h z) q (width q) := by
  unfold echo width
  split
  next l =>
    rw [min_eq_right (by omega),travel h z q q le_rfl,Nat.sub_self,post_eq]
    unfold sumTo
    rw [sum_range_succ,Nat.sub_self]
    change z.s q + _ + _ = _
    abel
  next l =>
    rw [min_eq_left (by omega),travel h z q 78 (by omega),ZMod.natCast_self]
    rfl

def initial (z : State) : Input := fun j => (z.x j,z.y j)
def homogeneous (h : Pattern) (v : Input) (j : J) : ℕ → T
  | 0 => (v j).1
  | t+1 => (if h t j then -homogeneous h v j t else homogeneous h v j t) + (v j).2

def impulse (h : Pattern) (v : Input) (t : ℕ) (j : J) :=
  if h t j then homogeneous h v j t else 0
def K (h : Pattern) (v : Input) (q : ℕ) := sumTo (impulse h v) q (width q)
def agree (h : Pattern) (z w : State) (q : ℕ) := ∀ i ≤ q, readout h z i = readout h w i

theorem pair_motion {h : Pattern} {z w : State} {q : ℕ} (a : agree h z w q) (j : J) :
    (run h z q).x j - (run h w q).x j =
      homogeneous h (initial z) j q - homogeneous h (initial w) j q ∧
    (run h z q).y j - (run h w q).y j = z.y j - w.y j := by
  induction q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    obtain ⟨p,r⟩ := ih (fun i l => a _ (by omega))
    have c : (run h z q).c = (run h w q).c := a q (by omega)
    rw [run,run,homogeneous,homogeneous]
    cases b : h q j <;> simp only [tick,call,b,initial,Bool.false_eq_true,ite_false,ite_true,c]
    all_goals
      constructor
      · first | linear_combination p + r | linear_combination -p + r
      · linear_combination r

theorem comparison {h : Pattern} {z w : State} {q : ℕ} (a : agree h z w q) :
    emit h z q - emit h w q = (echo h z q - echo h w q) +
      (K h (initial z) q - K h (initial w) q) := by
  have e : sumTo (inject h z) q (width q) - sumTo (inject h w) q (width q) =
      K h (initial z) q - K h (initial w) q := by
    unfold K sumTo
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold inject impulse
    split
    · exact (pair_motion (q:=q-j) (fun i l => a i (by omega)) (j:J)).1
    · rfl
  rw [rotation_identity,rotation_identity h w,←e]
  abel

theorem emit_same {h : Pattern} {z w : State} {N : ℕ} (a : agree h z w N)
    (q : ℕ) (l : q < N) : emit h z q = emit h w q := by
  have e := a (q+1) l
  rw [emission,emission,a q l.le] at e
  exact add_left_cancel e
end VolumeII.Arrival
