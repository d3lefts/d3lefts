import GSPActivationBounds

namespace Nightfall.GSP.Activation

/-- Coordinates are numbered in the order in which they arrive at the
observed head: physical indices 1,L,L-1,...,2. Thus the pullback of the
physical cyclic shift is successor in this coordinate system. -/
def cycle (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun i := if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩
  invFun i := if i.val=0 then ⟨n-1,by omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val+1<n
    · have h' : i.val+1≠0 := by omega
      simp [h,h']
    · have hi := i.isLt
      simp [h]
      omega
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val=0
    · have h' : ¬ n-1+1<n := by omega
      simp [h,h']
    · have hi := i.isLt
      have h' : i.val-1+1<n := by omega
      simp [h,h']
      omega

def cycleHead (n : ℕ) (hn : 0<n) : Fin n := ⟨0,hn⟩

def cycleNext (n : ℕ) (hn : 0<n) : Fin n := ⟨n-1,by omega⟩

theorem cycle_next_ne (n : ℕ) (hn : 0<n) (h2 : 2≤n) :
    cycleNext n hn ≠ cycleHead n hn := by
  intro h
  have he := congrArg Fin.val h
  simp [cycleNext,cycleHead] at he
  omega

theorem cycle_next_head (n : ℕ) (hn : 0<n) :
    cycle n hn (cycleNext n hn) = cycleHead n hn := by
  apply Fin.ext
  have h : ¬ n-1+1<n := by omega
  simp [cycle,cycleNext,cycleHead,h]

theorem orbit_comm {I : Type} (σ : I ≃ I) (t : ℕ) (i : I) :
    orbit σ t (σ i) = σ (orbit σ t i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => exact ih (σ i)

theorem cycle_orbit_val (n : ℕ) (hn : 0<n) (t : ℕ) :
    (orbit (cycle n hn) t (cycleHead n hn)).val = t % n := by
  induction t with
  | zero => simp [orbit,cycleHead]
  | succ t ih =>
    change (orbit (cycle n hn) t (cycle n hn (cycleHead n hn))).val = (t+1)%n
    rw [orbit_comm]
    have hcycle (i : Fin n) : (cycle n hn i).val =
        if i.val+1<n then i.val+1 else 0 := by
      by_cases h : i.val+1<n <;> simp [cycle,h]
    rw [hcycle,ih]
    have hmod : (t+1)%n = (t%n+1)%n := by
      rw [Nat.add_mod t 1 n, Nat.add_mod (t%n) 1 n, Nat.mod_mod]
    rw [hmod]
    have ht := Nat.mod_lt t hn
    by_cases h : t%n+1<n
    · simp [h,Nat.mod_eq_of_lt h]
    · have he : t%n+1=n := by omega
      simp [h,he]

theorem cycle_orbit_distinct (n : ℕ) (hn : 0<n) {k : ℕ} (hk : k≤n) :
    ∀ i<k, ∀ j<k, orbit (cycle n hn) i (cycleHead n hn) =
      orbit (cycle n hn) j (cycleHead n hn) → i=j := by
  intro i hi j hj h
  have he := congrArg Fin.val h
  rw [cycle_orbit_val,cycle_orbit_val,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hj hk)] at he
  exact he

theorem cycle_orbit_cover (n : ℕ) (hn : 0<n) :
    ∀ i : Fin n, ∃ j<n, orbit (cycle n hn) j (cycleHead n hn)=i := by
  intro i
  refine ⟨i.val,i.isLt,?_⟩
  apply Fin.ext
  rw [cycle_orbit_val,Nat.mod_eq_of_lt i.isLt]

/-- Specialization of the actual inverse proof, with no orbit assumption
left as a parameter, for every microscopic register length n ≥ 2. -/
theorem cyclic_step_bijective (n : ℕ) (hn : 0<n) (h2 : 2≤n)
    (m : Action) : Function.Bijective (step (cycle n hn) (cycleHead n hn) m) :=
  step_bijective (cycle n hn) (cycleHead n hn) (cycleNext n hn)
    (cycle_next_ne n hn h2) (cycle_next_head n hn) m

/-- All commands are explicit, including the idle tick between the u
block and the final g command. No action depends on hidden state. -/
def recoveryWord (n : ℕ) (t : ℕ) : Action :=
  ⟨0, if t<n then 1 else 0, if t=n+1 then 1 else 0⟩

theorem cyclic_full_recovery (n : ℕ) (hn : 0<n) (s z : State (Fin n))
    (h : ∀ t≤n+2, (traj (cycle n hn) (cycleHead n hn) (recoveryWord n) s t).c =
      (traj (cycle n hn) (cycleHead n hn) (recoveryWord n) z t).c) :
    s=z := by
  apply full_schedule_injective (cycle n hn) (cycleHead n hn)
    (recoveryWord n) n
  · intro t ht
    have he : t≠n+1 := by omega
    simp [recoveryWord,he]
  · intro t ht
    simp [recoveryWord,ht]
  · exact cycle_orbit_cover n hn
  · simp [recoveryWord]
  · exact h

def prefixWord (k : ℕ) (t : ℕ) : Action :=
  ⟨0, if t<k then 1 else 0, 0⟩

theorem cyclic_prefix_attainment (n : ℕ) (hn : 0<n) (τ k : ℕ)
    (hk : k≤τ-1) (hkn : k≤n) :
    (useful (cycle n hn) (cycleHead n hn) (prefixWord k) τ).card = k := by
  apply useful_card_schedule _ _ _ _ _ hk
  · intro j hj
    by_cases h : j<k
    · simp [prefixWord,h]
    · simp [prefixWord,h]
  · exact cycle_orbit_distinct n hn hkn

/-- Prefix equality, rather than just equality at a terminal tick,
forces equal actions of the same deterministic causal policy. -/
theorem policy_prefix_congr {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s z : State I) (t : ℕ)
    (h : ∀ j≤t, (policyTraj σ head π s j).1.c =
      (policyTraj σ head π z j).1.c) :
    (policyTraj σ head π s t).2 = (policyTraj σ head π z t).2 := by
  induction t with
  | zero => simpa [policyTraj] using h 0 (Nat.zero_le _)
  | succ t ih =>
    change (policyTraj σ head π s t).2 ++ [(policyTraj σ head π s (t+1)).1.c] =
      (policyTraj σ head π z t).2 ++ [(policyTraj σ head π z (t+1)).1.c]
    rw [ih (fun j hj => h j (by omega)), h (t+1) (le_refl _)]

theorem traj_prefix_congr {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m m' : ℕ → Action) (s : State I) (t : ℕ)
    (h : ∀ j<t, m j=m' j) :
    traj σ head m s t = traj σ head m' s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [traj]
    rw [h t (by omega), ih (fun j hj => h j (by omega))]

/-- Actual adaptive-record fiber, both directions. The actions in the
matrix are evaluated from a feasible reference run, not freely assigned
after the fact. Independent fixed seeds are simply parameters of π. -/
theorem causal_fiber_iff {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s z : State I) (τ : ℕ) :
    (∀ t≤τ, (policyTraj σ head π s t).1.c =
      (policyTraj σ head π z t).1.c) ↔
    s.c=z.c ∧ ∀ t<τ, rowEval σ head (recordedAction σ head π z) s z t=0 := by
  constructor
  · intro h
    apply (full_transcript_fiber σ head (recordedAction σ head π z) s z τ).mp
    intro t ht
    have hm : ∀ j<t, recordedAction σ head π s j = recordedAction σ head π z j := by
      intro j hj
      unfold recordedAction
      rw [policy_prefix_congr σ head π s z j (fun l hl => h l (by omega))]
    have he := traj_prefix_congr σ head (recordedAction σ head π s)
      (recordedAction σ head π z) s t hm
    rw [← he, ← policy_fixed, ← policy_fixed]
    exact h t ht
  · rintro ⟨hc,hr⟩ t ht
    have hp := causal_fiber_sufficient σ head π s z τ hc hr t ht
    have h := (full_transcript_fiber σ head (recordedAction σ head π z) s z τ).mpr ⟨hc,hr⟩
    rw [hp,policy_fixed]
    exact h t ht

theorem causal_passive_support {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s z : State I) (τ : ℕ) (hτ : 1≤τ)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) :
    (∀ t≤τ, (policyTraj σ head π s t).1.c =
      (policyTraj σ head π z t).1.c) ↔
    s.c=z.c ∧ s.a+s.b=z.a+z.b ∧
      ∀ i∈useful σ head (recordedAction σ head π z) τ,s.x i=z.x i := by
  rw [causal_fiber_iff, ← full_transcript_fiber]
  exact passive_support σ head (recordedAction σ head π z) s z τ hτ hg

/-- The equality of actual record prefixes also entails equality of all
commands through the horizon, so adjoining actions adds no constraints. -/
theorem causal_actions_congr {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (π : List F → Action) (s z : State I) (τ : ℕ)
    (h : ∀ t≤τ,(policyTraj σ head π s t).1.c =
      (policyTraj σ head π z t).1.c) :
    ∀ t≤τ, recordedAction σ head π s t=recordedAction σ head π z t := by
  intro t ht
  unfold recordedAction
  rw [policy_prefix_congr σ head π s z t (fun j hj => h j (le_trans hj ht))]

/-- Exact cardinality of the passive posterior support. The proof counts
the branch bit and the complement of the useful microscopic coordinates;
it neither assumes a rank formula nor approximates probabilities. -/
theorem passive_support_card {I : Type} [Fintype I] [DecidableEq I]
    (z : State I) (S : Finset I) :
    Nat.card {s : State I // s.c=z.c ∧ s.a+s.b=z.a+z.b ∧
      ∀ i∈S,s.x i=z.x i} = 2^(Fintype.card I-S.card+1) := by
  classical
  rw [← Nat.card_congr (passiveFiberEquiv z S)]
  let e : {i : I // i∉S} ≃ ↥(Finset.univ \ S) :=
    { toFun := fun i => ⟨i.val,by simp [i.property]⟩
      invFun := fun i => ⟨i.val,(Finset.mem_sdiff.mp
         (show i.val ∈ Finset.univ \ S from i.property)).2⟩
      left_inv := by intro i; rfl
      right_inv := by intro i; rfl }
  have hc : Fintype.card {i : I // i∉S} = Fintype.card I-S.card := by
    rw [Fintype.card_congr e]
    simp [Finset.card_sdiff,Finset.subset_univ]
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,ZMod.card,hc,pow_succ]
  omega

/-- Transport the count to the actual causal experiment. -/
theorem causal_passive_card {I : Type} [Fintype I] [DecidableEq I]
    (σ : I ≃ I) (head : I) (π : List F → Action) (z : State I)
    (τ : ℕ) (hτ : 1≤τ) (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) :
    Nat.card {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c =
      (policyTraj σ head π z t).1.c} =
      2^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card+1) := by
  let S := useful σ head (recordedAction σ head π z) τ
  let e : {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c =
      (policyTraj σ head π z t).1.c} ≃
      {s : State I // s.c=z.c ∧ s.a+s.b=z.a+z.b ∧ ∀ i∈S,s.x i=z.x i} :=
    { toFun := fun s => ⟨s.val,(causal_passive_support σ head π s.val z τ hτ hg).mp s.property⟩
      invFun := fun s => ⟨s.val,(causal_passive_support σ head π s.val z τ hτ hg).mpr s.property⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [Nat.card_congr e,passive_support_card]

end Nightfall.GSP.Activation
