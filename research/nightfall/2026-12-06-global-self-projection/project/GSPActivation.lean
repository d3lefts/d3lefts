import GSPCore

namespace Nightfall.GSP.Activation

open scoped BigOperators
abbrev F := ZMod 2

/-- The four actual registers of (8), with a permutation on coordinate
indices representing the pullback of the manuscript's cyclic shift. -/
@[ext] structure State (I : Type) where
  c : F
  a : F
  b : F
  x : I → F

structure Action where
  w : F
  u : F
  g : F

def step {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : Action) (s : State I) : State I :=
  ⟨s.c + s.a + (1-m.g)*s.b + m.w, s.a+s.x head,
    s.b+(1-m.u)*s.x head,
    fun i => s.x (σ i) + if i = head then s.c else 0⟩

/-- The inverse in Proposition 8.2, using the coordinate that carries the
old head without the center feedback. Subtraction equals addition in F₂. -/
def undo {I : Type} [DecidableEq I] (σ : I ≃ I) (head next : I)
    (m : Action) (s : State I) : State I :=
  let a := s.a-s.x next
  let b := s.b-(1-m.u)*s.x next
  let c := s.c-a-(1-m.g)*b-m.w
  ⟨c,a,b,fun i => s.x (σ.symm i) - if σ.symm i = head then c else 0⟩

theorem undo_step {I : Type} [DecidableEq I] (σ : I ≃ I)
    (head next : I) (hn : next ≠ head) (hs : σ next = head)
    (m : Action) (s : State I) :
    undo σ head next m (step σ head m s) = s := by
  have ha : (s.a + s.x head) - s.x head = s.a := by ring
  have hb : (s.b + (1-m.u)*s.x head) - (1-m.u)*s.x head = s.b := by ring
  have hc : (s.c+s.a+(1-m.g)*s.b+m.w)-s.a-(1-m.g)*s.b-m.w = s.c := by ring
  ext
  · simp [undo, step, hn, hs, ha, hb, hc]
  · simp [undo, step, hn, hs, ha]
  · simp [undo, step, hn, hs, hb]
  · simp [undo, step, hn, hs, ha, hb, hc]

theorem step_injective {I : Type} [DecidableEq I] (σ : I ≃ I)
    (head next : I) (hn : next ≠ head) (hs : σ next = head)
    (m : Action) : Function.Injective (step σ head m) :=
  Function.LeftInverse.injective (undo_step σ head next hn hs m)

/-- Permutation conclusion for every fixed action triple, not for feedback. -/
theorem step_bijective {I : Type} [DecidableEq I] [Fintype I]
    (σ : I ≃ I) (head next : I) (hn : next ≠ head) (hs : σ next = head)
    (m : Action) : Function.Bijective (step σ head m) := by
  classical
  letI : Fintype (State I) :=
    Fintype.ofEquiv (F × F × F × (I → F))
      { toFun := fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩
        invFun := fun z => (z.c,z.a,z.b,z.x)
        left_inv := by rintro ⟨c,a,b,x⟩; rfl
        right_inv := by intro z; cases z; rfl }
  exact (Finite.injective_iff_bijective).mp (step_injective σ head next hn hs m)

def traj {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s : State I) : ℕ → State I
  | 0 => s
  | t+1 => step σ head (m t) (traj σ head m s t)

/-- Rotation without feedback: used for the difference of two runs whose
center records agree. The same definition works on every horizon. -/
def free {I : Type} (σ : I ≃ I) (x : I → F) : ℕ → I → F
  | 0 => x
  | t+1 => fun i => free σ x t (σ i)

def orbit {I : Type} (σ : I ≃ I) : ℕ → I → I
  | 0 => id
  | t+1 => fun i => orbit σ t (σ i)

theorem free_orbit {I : Type} (σ : I ≃ I) (x : I → F) (t : ℕ) (i : I) :
    free σ x t i = x (orbit σ t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => exact ih (σ i)

def deltaX {I : Type} (s z : State I) : I → F := fun i => s.x i - z.x i

def branchA {I : Type} (σ : I ≃ I) (head : I) (s z : State I) (t : ℕ) : F :=
  s.a-z.a + ∑ j ∈ Finset.range t, free σ (deltaX s z) j head

def branchB {I : Type} (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (s z : State I) (t : ℕ) : F :=
  s.b-z.b + ∑ j ∈ Finset.range t, (1-(m j).u)*free σ (deltaX s z) j head

/-- No microscopic feedback remains in the difference if the observed
center prefixes agree. This is the affine-fiber recurrence, not an
assumption that the microscopic states or their encoded labels agree. -/
theorem branch_differences {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (t : ℕ)
    (h : ∀ j < t, (traj σ head m s j).c = (traj σ head m z j).c) :
    (∀ i, (traj σ head m s t).x i - (traj σ head m z t).x i =
      free σ (deltaX s z) t i) ∧
    (traj σ head m s t).a - (traj σ head m z t).a = branchA σ head s z t ∧
    (traj σ head m s t).b - (traj σ head m z t).b = branchB σ head m s z t := by
  induction t with
  | zero => simp [traj, free, deltaX, branchA, branchB]
  | succ t ih =>
    obtain ⟨hx,ha,hb⟩ := ih (fun j hj => h j (by omega))
    have hc := h t (by omega)
    constructor
    · intro i
      change ((traj σ head m s t).x (σ i) + (if i=head then (traj σ head m s t).c else 0)) -
        ((traj σ head m z t).x (σ i) + (if i=head then (traj σ head m z t).c else 0)) = _
      rw [hc]
      rw [add_sub_add_right_eq_sub]
      exact hx (σ i)
    · constructor
      · change ((traj σ head m s t).a + (traj σ head m s t).x head) -
          ((traj σ head m z t).a + (traj σ head m z t).x head) = _
        unfold branchA
        rw [Finset.sum_range_succ]
        calc
          _ = ((traj σ head m s t).a - (traj σ head m z t).a) +
              ((traj σ head m s t).x head - (traj σ head m z t).x head) := by ring
          _ = _ := by rw [ha, hx]; unfold branchA; ring
      · change ((traj σ head m s t).b + (1-(m t).u)*(traj σ head m s t).x head) -
          ((traj σ head m z t).b + (1-(m t).u)*(traj σ head m z t).x head) = _
        unfold branchB
        rw [Finset.sum_range_succ]
        calc
          _ = ((traj σ head m s t).b - (traj σ head m z t).b) +
              (1-(m t).u)*((traj σ head m s t).x head - (traj σ head m z t).x head) := by ring
          _ = _ := by rw [hb, hx]; unfold branchB; ring

/-- Evaluation of the exact homogeneous row d_t in Theorem 8.4 on
the difference (a-a', b-b', x-x') of two initial states. -/
def rowEval {I : Type} (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (s z : State I) (t : ℕ) : F :=
  s.a-z.a + (1-(m t).g)*(s.b-z.b) +
    ∑ j ∈ Finset.range t,
      (1+(1-(m t).g)*(1-(m j).u))*deltaX s z (orbit σ j head)

theorem rowEval_eq_branches {I : Type} (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (t : ℕ) :
    rowEval σ head m s z t =
      branchA σ head s z t + (1-(m t).g)*branchB σ head m s z t := by
  unfold rowEval branchA branchB
  simp only [free_orbit]
  simp only [add_mul, one_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem center_difference {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (t : ℕ)
    (h : ∀ j ≤ t, (traj σ head m s j).c = (traj σ head m z j).c) :
    (traj σ head m s (t+1)).c - (traj σ head m z (t+1)).c =
      rowEval σ head m s z t := by
  obtain ⟨_,ha,hb⟩ := branch_differences σ head m s z t (fun j hj => h j (by omega))
  rw [rowEval_eq_branches, ←ha, ←hb]
  change ((traj σ head m s t).c + (traj σ head m s t).a +
      (1-(m t).g)*(traj σ head m s t).b + (m t).w) -
    ((traj σ head m z t).c + (traj σ head m z t).a +
      (1-(m t).g)*(traj σ head m z t).b + (m t).w) = _
  rw [h t (le_refl t)]
  ring

/-- Both directions of the actual fixed-word transcript fiber. Given a
feasible transcript, choose z producing it: the entire fiber is precisely
the translate of ker D_h (and equality of the initial center). -/
theorem full_transcript_fiber {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (τ : ℕ) :
    (∀ t ≤ τ, (traj σ head m s t).c = (traj σ head m z t).c) ↔
      s.c = z.c ∧ ∀ t < τ, rowEval σ head m s z t = 0 := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), ?_⟩
    intro t ht
    rw [←center_difference σ head m s z t (fun j hj => h j (by omega)),
      h (t+1) (by omega), sub_self]
  · rintro ⟨hc,hr⟩
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => exact hc
      | succ k =>
        apply sub_eq_zero.mp
        rw [center_difference σ head m s z k (fun j hj => ih j (by omega) (by omega))]
        exact hr k (by omega)

/-- Fixed action word reduction is valid for a causal controller, including
one with arbitrary deterministic internal state: the controller can be
unrolled into a function of the record prefix and fixed initial seed.
No future record is passed to the policy. -/
def policyTraj {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s : State I) : ℕ → State I × List F
  | 0 => (s,[s.c])
  | t+1 =>
    let prev := policyTraj σ head π s t
    let nxt := step σ head (π prev.2) prev.1
    (nxt, prev.2 ++ [nxt.c])

def recordedAction {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s : State I) (t : ℕ) : Action :=
  π (policyTraj σ head π s t).2

theorem policy_fixed {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s : State I) (t : ℕ) :
    (policyTraj σ head π s t).1 = traj σ head (recordedAction σ head π s) s t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [policyTraj, traj, recordedAction, ih]

def fixedHistory {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s : State I) : ℕ → List F
  | 0 => [s.c]
  | t+1 => fixedHistory σ head m s t ++ [(traj σ head m s (t+1)).c]

theorem policy_history {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s : State I) (t : ℕ) :
    (policyTraj σ head π s t).2 =
      fixedHistory σ head (recordedAction σ head π s) s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (policyTraj σ head π s t).2 ++ [(policyTraj σ head π s (t+1)).1.c] = _
    rw [ih, policy_fixed]
    rfl

theorem fixedHistory_congr {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (t : ℕ)
    (h : ∀ j ≤ t, (traj σ head m s j).c = (traj σ head m z j).c) :
    fixedHistory σ head m s t = fixedHistory σ head m z t := by
  induction t with
  | zero => simpa [fixedHistory, traj] using h 0 (by omega)
  | succ t ih =>
    simp only [fixedHistory]
    rw [ih (fun j hj => h j (by omega)), h (t+1) (by omega)]

/-- The row constraints really suffice under feedback, not just for a
frozen nonadaptive word. Matching prefixes force matching actual actions. -/
theorem causal_fiber_sufficient {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s z : State I) (τ : ℕ)
    (hc : s.c = z.c)
    (hr : ∀ t < τ, rowEval σ head (recordedAction σ head π z) s z t = 0) :
    ∀ t ≤ τ, policyTraj σ head π s t =
      (traj σ head (recordedAction σ head π z) s t,
        (policyTraj σ head π z t).2) := by
  let m := recordedAction σ head π z
  have h := (full_transcript_fiber σ head m s z τ).mpr ⟨hc,hr⟩
  intro t ht
  induction t with
  | zero => simp [policyTraj, traj, hc]
  | succ t ih =>
    have hp := ih (by omega)
    have hnext : (traj σ head m s (t+1)).c = (policyTraj σ head π z (t+1)).1.c := by
      rw [policy_fixed]
      exact h (t+1) (by omega)
    change (let prev := policyTraj σ head π s t
            let nxt := step σ head (π prev.2) prev.1
            (nxt,prev.2 ++ [nxt.c])) = _
    rw [hp]
    change (traj σ head m s (t+1),
      (policyTraj σ head π z t).2 ++ [(traj σ head m s (t+1)).c]) = _
    rw [hnext]
    rfl

/-- Binary row coefficient when g=0: 1+(1-u)=u. -/
theorem passive_coeff (u : F) : 1+(1-0)*(1-u) = u := by
  have hu := ZMod.val_lt u
  have h : u.val = 0 ∨ u.val = 1 := by omega
  rcases h with h | h
  · have hz : u = 0 := (ZMod.val_injective 2) (by simpa [ZMod.val_zero] using h)
    rw [hz]
    decide
  · have ho : u = 1 := (ZMod.val_injective 2) (by simpa [ZMod.val_one_eq_one_mod] using h)
    rw [ho]
    decide

theorem rowEval_passive {I : Type} (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (s z : State I) (t : ℕ) (hg : (m t).g = 0) :
    rowEval σ head m s z t = s.a-z.a + (s.b-z.b) +
      ∑ j ∈ Finset.range t, (m j).u * deltaX s z (orbit σ j head) := by
  unfold rowEval
  rw [hg]
  simp only [sub_zero, one_mul] at *
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := passive_coeff (m j).u
  simp only [sub_zero, one_mul] at h
  rw [h]

/-- For g=0, the exact constraints are the branch sum and one original
coordinate per useful activation (including repeated orbit visits).
No condition on x is imposed by the last activation. -/
theorem passive_rows_iff {I : Type} (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (s z : State I) (τ : ℕ) (hτ : 1 ≤ τ)
    (hg : ∀ t < τ, (m t).g = 0) :
    (∀ t < τ, rowEval σ head m s z t = 0) ↔
      s.a-z.a + (s.b-z.b) = 0 ∧
      ∀ j, j+1 < τ → (m j).u * deltaX s z (orbit σ j head) = 0 := by
  constructor
  · intro h
    have h0 := h 0 (by omega)
    rw [rowEval_passive σ head m s z 0 (hg 0 (by omega))] at h0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at h0
    refine ⟨h0, ?_⟩
    intro j hj
    have a := h j (by omega)
    have b := h (j+1) hj
    rw [rowEval_passive σ head m s z j (hg j (by omega))] at a
    rw [rowEval_passive σ head m s z (j+1) (hg (j+1) hj), Finset.sum_range_succ] at b
    linear_combination b - a
  · rintro ⟨h0,hx⟩ t ht
    rw [rowEval_passive σ head m s z t (hg t ht), h0, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    exact hx j (by have := Finset.mem_range.mp hj; omega)

theorem passive_transcript_fiber {I : Type} [DecidableEq I] (σ : I ≃ I)
    (head : I) (m : ℕ → Action) (s z : State I) (τ : ℕ) (hτ : 1 ≤ τ)
    (hg : ∀ t < τ, (m t).g = 0) :
    (∀ t ≤ τ, (traj σ head m s t).c = (traj σ head m z t).c) ↔
      s.c = z.c ∧ s.a-z.a+(s.b-z.b)=0 ∧
      ∀ j, j+1 < τ → (m j).u * deltaX s z (orbit σ j head) = 0 := by
  rw [full_transcript_fiber, passive_rows_iff σ head m s z τ hτ hg]

end Nightfall.GSP.Activation
