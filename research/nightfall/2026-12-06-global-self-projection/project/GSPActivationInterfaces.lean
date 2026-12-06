import GSPActivationMicro

namespace Nightfall.GSP.Activation

open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

def restrictedAction (w : F) : Action := ⟨w,0,0⟩
def brokenAction (w u : F) : Action := ⟨w,u,0⟩
def restrictedLabel (s : State I) : F×F := (s.c,s.a+s.b)
def brokenLabel (s : State I) : F×F×(I→F) := (s.c,s.a+s.b,s.x)

def restrictedNext (w : F) (p : F×F) : F×F := (p.1+p.2+w,p.2)

def brokenNext (σ : I ≃ I) (head : I) (w u : F)
    (p : F×F×(I→F)) : F×F×(I→F) :=
  (p.1+p.2.1+w,p.2.1+u*p.2.2 head,
    fun i => p.2.2 (σ i)+if i=head then p.1 else 0)

theorem binary_cancel (x : F) : x+x=0 := by
  rcases bit_zero_or_one x with h | h <;> rw [h] <;> decide

theorem restricted_commutes (σ : I ≃ I) (head : I) (w : F) (s : State I) :
    restrictedLabel (step σ head (restrictedAction w) s)=
      restrictedNext w (restrictedLabel s) := by
  apply Prod.ext
  · simp [restrictedLabel,step,restrictedAction,restrictedNext,add_assoc]
  · simp [restrictedLabel,step,restrictedAction,restrictedNext]
    calc
      _ = s.a+s.b+(s.x head+s.x head) := by ring
      _ = _ := by rw [binary_cancel,add_zero]

theorem broken_commutes (σ : I ≃ I) (head : I) (w u : F) (s : State I) :
    brokenLabel (step σ head (brokenAction w u) s)=
      brokenNext σ head w u (brokenLabel s) := by
  apply Prod.ext
  · simp [brokenLabel,step,brokenAction,brokenNext,add_assoc]
  · apply Prod.ext
    · rcases bit_zero_or_one u with h|h
      · rw [h]
        simp [brokenLabel,step,brokenAction,brokenNext]
        calc
          _ = s.a+s.b+(s.x head+s.x head) := by ring
          _ = _ := by rw [binary_cancel,add_zero]
      · rw [h]
        simp [brokenLabel,step,brokenAction,brokenNext]
        ring
    · rfl

theorem restricted_trace_iff (σ : I ≃ I) (head : I) (s z : State I) :
    (∀ m : ℕ→F,∀ t,(traj σ head (fun j => restrictedAction (m j)) s t).c=
      (traj σ head (fun j => restrictedAction (m j)) z t).c) ↔
      restrictedLabel s=restrictedLabel z := by
  constructor
  · intro h
    have h0 := h (fun _ => 0) 0
    have h1 := h (fun _ => 0) 1
    change s.c=z.c at h0
    change s.c+s.a+(1-0)*s.b+0=z.c+z.a+(1-0)*z.b+0 at h1
    simp only [sub_zero,one_mul,add_zero] at h1
    rw [h0] at h1
    exact Prod.ext h0 (add_left_cancel (by simpa only [add_assoc] using h1))
  · intro h m t
    have hlabel : ∀ t,restrictedLabel (traj σ head (fun j => restrictedAction (m j)) s t)=
      restrictedLabel (traj σ head (fun j => restrictedAction (m j)) z t) := by
      intro t
      induction t with
      | zero => exact h
      | succ t ih =>
        simp only [traj,restricted_commutes,ih]
    exact congrArg Prod.fst (hlabel t)

theorem broken_trace_iff (n : ℕ) (hn : 0<n) (s z : State (Fin n)) :
    (∀ w u : ℕ→F,∀ t,(traj (cycle n hn) (cycleHead n hn)
      (fun j => brokenAction (w j) (u j)) s t).c=
      (traj (cycle n hn) (cycleHead n hn)
      (fun j => brokenAction (w j) (u j)) z t).c) ↔ brokenLabel s=brokenLabel z := by
  constructor
  · intro h
    let m := prefixWord n
    have hr : ∀ t≤n+1,(traj (cycle n hn) (cycleHead n hn) m s t).c=
      (traj (cycle n hn) (cycleHead n hn) m z t).c := by
      intro t ht
      exact h (fun _ => 0) (fun j => if j<n then 1 else 0) t
    have hs := (passive_support (cycle n hn) (cycleHead n hn) m s z
      (n+1) (by omega) (by intro t ht; rfl)).mp hr
    have hx : s.x=z.x := by
      funext i
      obtain ⟨j,hj,hji⟩ := cycle_orbit_cover n hn i
      apply hs.2.2
      apply Finset.mem_image.mpr
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simp [m,prefixWord,hj]⟩,hji⟩
    exact Prod.ext hs.1 (Prod.ext hs.2.1 hx)
  · intro h w u t
    have hlabel : ∀ t,brokenLabel (traj (cycle n hn) (cycleHead n hn)
      (fun j => brokenAction (w j) (u j)) s t)=
      brokenLabel (traj (cycle n hn) (cycleHead n hn)
      (fun j => brokenAction (w j) (u j)) z t) := by
      intro t
      induction t with
      | zero => exact h
      | succ t ih => simp only [traj,broken_commutes,ih]
    exact congrArg Prod.fst (hlabel t)

theorem full_trace_iff (n : ℕ) (hn : 0<n) (s z : State (Fin n)) :
    (∀ m : ℕ→Action,∀ t,(traj (cycle n hn) (cycleHead n hn) m s t).c=
      (traj (cycle n hn) (cycleHead n hn) m z t).c) ↔ s=z := by
  constructor
  · intro h
    exact cyclic_full_recovery n hn s z (fun t ht => h (recoveryWord n) t)
  · intro h
    subst z
    intros
    rfl

/-- The actual restricted weak network retains c,a,b but freezes the
two branch labels, rather than assuming preservation of their
microscopic intermediate states. -/
def weakRestrictedNext (w : F) (p : F×F×F) : F×F×F :=
  (p.1+p.2.1+p.2.2+w,p.2.1,p.2.2)

def weakRestrictedLabel (p : F×F×F) : F×F := (p.1,p.2.1+p.2.2)

theorem weak_restricted_factor (w : F) (p : F×F×F) :
    weakRestrictedLabel (weakRestrictedNext w p)=
      restrictedNext w (weakRestrictedLabel p) := by
  apply Prod.ext
  · simp [weakRestrictedLabel,weakRestrictedNext,restrictedNext,add_assoc]
  · rfl

def weakRestrictedTraj (m : ℕ→F) (p : F×F×F) : ℕ→F×F×F
  | 0 => p
  | t+1 => weakRestrictedNext (m t) (weakRestrictedTraj m p t)

theorem weak_restricted_exact (σ : I ≃ I) (head : I) (m : ℕ→F) (s : State I) (t : ℕ) :
    (weakRestrictedTraj m (s.c,s.a,s.b) t).1=
      (traj σ head (fun j => restrictedAction (m j)) s t).c := by
  have h : ∀ t,weakRestrictedLabel (weakRestrictedTraj m (s.c,s.a,s.b) t)=
    restrictedLabel (traj σ head (fun j => restrictedAction (m j)) s t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [weakRestrictedTraj,weak_restricted_factor,traj,restricted_commutes,ih]
  exact congrArg Prod.fst (h t)

/-- Separate arbitrary local encoders in the restricted model must
retain both branch bits and the center. The microscopic encoder may
be constant. -/
theorem restricted_local_necessary {C A B Z : Type}
    (σ : I ≃ I) (head : I)
    (ec : F→C) (ea : F→A) (eb : F→B) (ex : (I→F)→Z)
    (predict : C→A→B→Z→ℕ→F)
    (h : ∀ s : State I,∀ t,predict (ec s.c) (ea s.a) (eb s.b) (ex s.x) t=
      (traj σ head (fun _ => restrictedAction 0) s t).c) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb := by
  refine ⟨?_,?_,?_⟩
  · intro u v he
    have h1 := h ⟨u,0,0,0⟩ 0
    have h2 := h ⟨v,0,0,0⟩ 0
    rw [he] at h1
    exact h1.symm.trans h2
  · intro u v he
    have h1 := h ⟨0,u,0,0⟩ 1
    have h2 := h ⟨0,v,0,0⟩ 1
    rw [he] at h1
    simpa [traj,step,restrictedAction] using h1.symm.trans h2
  · intro u v he
    have h1 := h ⟨0,0,u,0⟩ 1
    have h2 := h ⟨0,0,v,0⟩ 1
    rw [he] at h1
    simpa [traj,step,restrictedAction] using h1.symm.trans h2

/-- The strong original dynamics forces every microscopic coordinate
even under the restricted interface. This argument does not infer
strong necessity from distinguishable center histories. -/
theorem restricted_strong_micro {C A B Z : Type}
    (n : ℕ) (hn : 0<n)
    (ec : F→C) (ea : F→A) (eb : F→B) (ex : (Fin n→F)→Z)
    (hc : Function.Injective ec) (ha : Function.Injective ea)
    (hstep : ∀ s z : State (Fin n),
      ec s.c=ec z.c → ea s.a=ea z.a → eb s.b=eb z.b → ex s.x=ex z.x →
      let s' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) s
      let z' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) z
      ec s'.c=ec z'.c ∧ ea s'.a=ea z'.a ∧ eb s'.b=eb z'.b ∧ ex s'.x=ex z'.x) :
    Function.Injective ex := by
  intro u v he
  let s : State (Fin n) := ⟨0,0,0,u⟩
  let z : State (Fin n) := ⟨0,0,0,v⟩
  let σ := cycle n hn
  let head := cycleHead n hn
  let m := fun _ : ℕ => restrictedAction 0
  have hall : ∀ t,
      let a := traj σ head m s t
      let b := traj σ head m z t
      ec a.c=ec b.c ∧ ea a.a=ea b.a ∧ eb a.b=eb b.b ∧ ex a.x=ex b.x := by
    intro t
    induction t with
    | zero => exact ⟨rfl,rfl,rfl,he⟩
    | succ t ih =>
      exact hstep _ _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  have hcenter : ∀ t,(traj σ head m s t).c=(traj σ head m z t).c :=
    fun t => hc (hall t).1
  have hbranch : ∀ t,(traj σ head m s t).a=(traj σ head m z t).a :=
    fun t => ha (hall t).2.1
  funext i
  obtain ⟨j,hj,hji⟩ := cycle_orbit_cover n hn i
  have hhead : (traj σ head m s j).x head=(traj σ head m z j).x head := by
    have h := hbranch (j+1)
    change (traj σ head m s j).a+(traj σ head m s j).x head=
      (traj σ head m z j).a+(traj σ head m z j).x head at h
    rw [hbranch j] at h
    exact add_left_cancel h
  have hd := (branch_differences σ head m s z j (fun t _ => hcenter t)).1 head
  rw [hhead,sub_self,free_orbit,hji] at hd
  exact sub_eq_zero.mp hd.symm

end Nightfall.GSP.Activation
