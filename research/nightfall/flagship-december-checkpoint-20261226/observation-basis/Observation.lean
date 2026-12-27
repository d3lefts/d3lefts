import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- Exact comparisons of records. No effectiveness assumptions on the interpreter.
   In particular, the first diagonal is independent of any continuity condition. -/
namespace Observation

variable {X Y Z : Type}

def Same (f : X → Y) (g : X → Z) : Prop :=
  ∀ a b, f a = f b ↔ g a = g b

def reveal (A : X → Prop) [DecidablePred A] (p : X × Bool) : X × Bool :=
  (p.1, if A p.1 then p.2 else false)

theorem read_bit (A : X → Prop) [DecidablePred A] (x : X) :
    reveal A (x,false) = reveal A (x,true) ↔ ¬ A x := by
  by_cases h : A x <;> simp [reveal,h]

/-- A code x may stand for a whole program or just its final collision test. -/
theorem diagonal (collide : X → X → Prop) :
    ∃ A : X → Prop, ∀ x, ¬ (collide x x ↔ ¬ A x) := by
  refine ⟨fun x => collide x x, ?_⟩
  intro x h
  have hn : ¬ collide x x := fun q => (h.mp q) q
  exact hn (h.mpr hn)

theorem no_reader (P : X → X × Bool → Y) :
    ∃ A : X → Prop, ∃ inst : DecidablePred A,
      ∀ x, ¬ Same (P x) (@reveal X A inst) := by
  classical
  obtain ⟨A,hA⟩ := diagonal (fun i j => P i (j,false) = P i (j,true))
  refine ⟨A, inferInstance, ?_⟩
  intro i hi
  exact hA i ((hi (i,false) (i,true)).trans (read_bit A i))

def loses (g : X → X) (n : ℕ) (a b : X) : Prop :=
  (g^[n]) a = (g^[n]) b

theorem loss_persists (g : X → X) {a b : X} {i j : ℕ} (le : i ≤ j)
    (h : loses g i a b) : loses g j a b := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
  unfold loses at *
  rw [hm,Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply, h]

/-- Incomparable records need more than powers of one fixed operation. -/
theorem two_needed {E : Type} (start : X → E) (g : E → E) (i j : ℕ)
    (f : X → Y) (k : X → Z) {a b c d : X}
    (h : f a = f b) (h' : k a ≠ k b) (u : k c = k d) (u' : f c ≠ f d) :
    ¬ (Same f (fun x => (g^[i]) (start x)) ∧ Same k (fun x => (g^[j]) (start x))) := by
  rintro ⟨p,q⟩
  rcases le_total i j with l|l
  · exact h' ((q a b).mpr (loss_persists g (a:=start a) (b:=start b) l ((p a b).mp h)))
  · exact u' ((p c d).mpr (loss_persists g (a:=start c) (b:=start d) l ((q c d).mp u)))

theorem first_loss {A B C : Type} (initial : A → B) (rest : B → C)
    {x y : A} (h : initial x = initial y) :
    rest (initial x) = rest (initial y) := congrArg rest h

/-- Bound a chain in any pseudometric, assuming the consecutive jumps. -/
theorem chain (d : X → X → ℝ) (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (x : ℕ → X) (r : ℝ)
    (n : ℕ) (step : ∀ i < n, d (x i) (x (i+1)) ≤ r) :
    d (x 0) (x n) ≤ (n : ℝ) * r := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have h := ih (fun i h => step i (Nat.lt_succ_of_lt h))
    have g := step n (Nat.lt_succ_self n)
    have T := tri (x 0) (x n) (x (n+1))
    rw [Nat.cast_succ]
    linarith

def Dom (b a : ℕ → ℕ) : Prop := ∃ k, ∀ n ≥ k, a n ≤ b n

/-- Even eventual domination cannot be witnessed by a sequence of moduli. -/
theorem countable_fails (b : ℕ → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, ∀ j, ¬ Dom (b j) a := by
  let a (n : ℕ) := (∑ i ∈ Finset.range (n+1), b i n) + 1
  refine ⟨a, ?_⟩
  rintro j ⟨k,h⟩
  let n := k+j
  have hj : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by unfold n; omega)
  have hu : b j n ≤ ∑ i ∈ Finset.range (n+1), b i n :=
    Finset.single_le_sum (f := fun i => b i n) (fun _ _ => Nat.zero_le _) hj
  have hle := h n (by unfold n; omega)
  unfold a at hle
  omega

/-- A scale envelope that is forced by every test rate is a dominating family. -/
theorem envelope {I : Type} (b : I → ℕ → ℕ)
    (witness : ∀ a : ℕ → ℕ, ∃ (j : I) (k : ℕ) (gap eps : ℝ),
      eps < gap ∧ ∀ n ≥ k, b j n ≤ a n → gap ≤ eps) :
    ∀ a, ∃ j, Dom (b j) a := by
  intro a
  obtain ⟨j,k,d,r,h,hh⟩ := witness a
  refine ⟨j,k,?_⟩
  intro n hn
  have hn' : ¬ (b j n ≤ a n) := fun bad => (not_le.mpr h) (hh n hn bad)
  exact le_of_lt (lt_of_not_ge hn')

/-- A finite deterministic transcript on the zero input can be replayed
    by any input annihilated by each probe on that transcript. -/
def transcript {E : Type} (p : List ℝ → E → ℝ) (x : E) : ℕ → List ℝ
  | 0 => []
  | n+1 => let h := transcript p x n; p h x :: h

theorem replay {E : Type} (p : List ℝ → E → ℝ) (x y : E) (n : ℕ)
    (h : ∀ i < n, p (transcript p x i) x = p (transcript p x i) y) :
    transcript p x n = transcript p y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp only [transcript]
    rw [← t, h n (Nat.lt_succ_self n)]

theorem nobody_decodes {E : Type} (p : List ℝ → E → ℝ) (x y : E) (n : ℕ)
    (h : ∀ i < n, p (transcript p x i) x = p (transcript p x i) y)
    (g : E → ℝ) (neq : g x ≠ g y) :
    ¬ ∃ decode : List ℝ → ℝ, ∀ z, decode (transcript p z n) = g z := by
  rintro ⟨decode, ok⟩
  apply neq
  rw [← ok x, ← ok y, replay p x y n h]


/-- Each record cell allows both endpoints. Optimal radius forces its centre. -/
theorem forced_midpoint (c r y : ℝ)
    (lo : |y - (c - r)| ≤ r) (hi : |y - (c + r)| ≤ r) :
    y = c := by
  have l := (abs_le.mp lo).2
  have h := (abs_le.mp hi).1
  linarith

/-- If distinct centres cannot receive the same name, exact equality of
    the realized partition follows from the error bound and injective naming. -/
theorem exact_partition (s : X → Y) (name : Y → ℝ) (inj : Function.Injective name)
    (c : X → ℝ) (r : ℝ)
    (lo : ∀ i, |name (s i) - (c i - r)| ≤ r)
    (hi : ∀ i, |name (s i) - (c i + r)| ≤ r) : Same s c := by
  have h : ∀ i, name (s i) = c i := fun i => forced_midpoint (c i) r _ (lo i) (hi i)
  intro a b
  rw [← h a, ← h b]
  exact inj.eq_iff.symm


end Observation
#print axioms Observation.read_bit
#print axioms Observation.diagonal
#print axioms Observation.no_reader
#print axioms Observation.loss_persists
#print axioms Observation.two_needed
#print axioms Observation.first_loss
#print axioms Observation.chain
#print axioms Observation.countable_fails
#print axioms Observation.envelope
#print axioms Observation.replay
#print axioms Observation.nobody_decodes
#print axioms Observation.forced_midpoint
#print axioms Observation.exact_partition
