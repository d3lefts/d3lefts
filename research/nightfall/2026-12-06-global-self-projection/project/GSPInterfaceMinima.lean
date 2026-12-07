import GSPMilestoneEndpoints

namespace Nightfall.GSP.Activation
open scoped BigOperators

section Central
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Full action-word predictors, with no restriction on their updates
or encoding function. A section of the literal predictive label
produces the alphabet injection. -/
theorem predictive_card_lower {S T Y W : Type} [Fintype T] [Fintype Y]
    (label : S→Y) (hs : Function.Surjective label)
    (obs : S→W→F) (e : S→T) (pred : T→W→F)
    (hp : ∀ s w,pred (e s) w=obs s w)
    (heq : ∀ s z,(∀ w,obs s w=obs z w)→label s=label z) :
    Fintype.card Y≤Fintype.card T := by
  classical
  let r : Y→S := fun y=>Classical.choose (hs y)
  have hr : ∀ y,label (r y)=y := fun y=>Classical.choose_spec (hs y)
  apply Fintype.card_le_of_injective (fun y=>e (r y))
  intro y z hh
  have he : label (r y)=label (r z) := heq _ _ fun w=>by
    rw [←hp,←hp]
    exact congrArg (fun t=>pred t w) hh
  simpa only [hr] using he

end Central

section ActualPlant
variable (n : ℕ) (hn : 0<n)

abbrev RWords := ℕ→F
abbrev BWords := (ℕ→F)×(ℕ→F)
abbrev FWords := ℕ→Action

def restrictedObs (s : State (Fin n)) (m : RWords) (t : ℕ) : F :=
  (traj (cycle n hn) (cycleHead n hn) (fun j=>restrictedAction (m j)) s t).c

def brokenObs (s : State (Fin n)) (m : BWords) (t : ℕ) : F :=
  (traj (cycle n hn) (cycleHead n hn) (fun j=>brokenAction (m.1 j) (m.2 j)) s t).c

def fullObs (s : State (Fin n)) (m : FWords) (t : ℕ) : F :=
  (traj (cycle n hn) (cycleHead n hn) m s t).c

theorem restricted_central_minimum {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→RWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=restrictedObs n hn s m t) :
    2^2≤Fintype.card T := by
  have hs : Function.Surjective (restrictedLabel : State (Fin n)→_) :=
    fun z=>⟨⟨z.1,z.2,0,0⟩,by simp [restrictedLabel]⟩
  have h := predictive_card_lower restrictedLabel hs
    (fun s (w : RWords×ℕ)=>restrictedObs n hn s w.1 w.2) e
    (fun z w=>p z w.1 w.2) (fun s w=>hp s w.1 w.2)
    (fun s z he=>(restricted_trace_iff (cycle n hn) (cycleHead n hn) s z).mp
      (fun m t=>he (m,t)))
  simpa [F,Fintype.card_prod,ZMod.card] using h

theorem broken_central_minimum {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→BWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=brokenObs n hn s m t) :
    2^(n+2)≤Fintype.card T := by
  have hs : Function.Surjective (brokenLabel : State (Fin n)→_) :=
    fun z=>⟨⟨z.1,z.2.1,0,z.2.2⟩,by simp [brokenLabel]⟩
  have h := predictive_card_lower brokenLabel hs
    (fun s (w : BWords×ℕ)=>brokenObs n hn s w.1 w.2) e
    (fun z w=>p z w.1 w.2) (fun s w=>hp s w.1 w.2)
    (fun s z he=>(broken_trace_iff n hn s z).mp
      (fun w u t=>he ((w,u),t)))
  have hc : Fintype.card (F×F×(Fin n→F))=2^(n+2) := by
    simp [F,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] <;> ring
  rwa [hc] at h

theorem full_central_minimum {T : Type} [Fintype T]
    (e : State (Fin n)→T) (p : T→FWords→ℕ→F)
    (hp : ∀ s m t,p (e s) m t=fullObs n hn s m t) :
    2^(n+3)≤Fintype.card T := by
  have h := predictive_card_lower id Function.surjective_id
    (fun s (w : FWords×ℕ)=>fullObs n hn s w.1 w.2) e
    (fun z w=>p z w.1 w.2) (fun s w=>hp s w.1 w.2)
    (fun s z he=>(full_trace_iff n hn s z).mp (fun m t=>he (m,t)))
  simpa only [state_card,Fintype.card_fin] using h

/-- The actual restricted and broken central labels suffice for all
words, via their already certified closed transition equations. -/
theorem restricted_central_attains :
    ∃ p : (F×F)→RWords→ℕ→F,
      ∀ s m t,p (restrictedLabel s) m t=restrictedObs n hn s m t := by
  classical
  let rep : F×F→State (Fin n) := fun z=>⟨z.1,z.2,0,0⟩
  refine ⟨fun z=>restrictedObs n hn (rep z),?_⟩
  intro s m t
  exact (restricted_trace_iff (cycle n hn) (cycleHead n hn) _ _).mpr
    (by simp [rep,restrictedLabel]) m t

theorem broken_central_attains :
    ∃ p : (F×F×(Fin n→F))→BWords→ℕ→F,
      ∀ s m t,p (brokenLabel s) m t=brokenObs n hn s m t := by
  classical
  let rep : F×F×(Fin n→F)→State (Fin n) := fun z=>⟨z.1,z.2.1,0,z.2.2⟩
  refine ⟨fun z=>brokenObs n hn (rep z),?_⟩
  intro s m t
  exact (broken_trace_iff n hn _ _).mpr
    (by simp [rep,brokenLabel]) m.1 m.2 t

variable {C A B Z : Type}
variable (ec : F→C) (ea : F→A) (eb : F→B) (ex : (Fin n→F)→Z)

theorem restricted_product_minimum
    (p : C→A→B→Z→RWords→ℕ→F)
    (hp : ∀ s m t,p (ec s.c) (ea s.a) (eb s.b) (ex s.x) m t=
      restrictedObs n hn s m t) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb :=
  restricted_local_necessary (cycle n hn) (cycleHead n hn) ec ea eb ex
    (fun c a b x t=>p c a b x 0 t) (fun s t=>hp s 0 t)

theorem broken_product_minimum
    (p : C→A→B→Z→BWords→ℕ→F)
    (hp : ∀ s m t,p (ec s.c) (ea s.a) (eb s.b) (ex s.x) m t=
      brokenObs n hn s m t) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      Function.Injective ex := by
  have hr := restricted_product_minimum n hn ec ea eb ex
    (fun c a b x m t=>p c a b x (m,0) t) (fun s m t=>hp s (m,0) t)
  refine ⟨hr.1,hr.2.1,hr.2.2,?_⟩
  intro u v huv
  let s : State (Fin n) := ⟨0,0,0,u⟩
  let z : State (Fin n) := ⟨0,0,0,v⟩
  have h : ∀ w a t,brokenObs n hn s (w,a) t=brokenObs n hn z (w,a) t := by
    intro w a t
    rw [←hp,←hp]
    change p (ec 0) (ea 0) (eb 0) (ex u) (w,a) t =
      p (ec 0) (ea 0) (eb 0) (ex v) (w,a) t
    rw [huv]
  exact congrArg Prod.snd (congrArg Prod.snd ((broken_trace_iff n hn s z).mp h))

theorem full_product_minimum
    (p : C→A→B→Z→FWords→ℕ→F)
    (hp : ∀ s m t,p (ec s.c) (ea s.a) (eb s.b) (ex s.x) m t=
      fullObs n hn s m t) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      Function.Injective ex :=
  broken_product_minimum n hn ec ea eb ex
    (fun c a b x m t=>p c a b x (fun j=>brokenAction (m.1 j) (m.2 j)) t)
    (fun s m t=>hp s _ t)

/-- Strong evolution at the restricted action 0 alone forces all four
register encoders to be injective, with no linearity assumption. -/
theorem restricted_strong_minimum
    (hc : Function.Injective ec)
    (hstep : ∀ s z : State (Fin n),
      ec s.c=ec z.c → ea s.a=ea z.a → eb s.b=eb z.b → ex s.x=ex z.x →
      let s' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) s
      let z' := step (cycle n hn) (cycleHead n hn) (restrictedAction 0) z
      ec s'.c=ec z'.c ∧ ea s'.a=ea z'.a ∧ eb s'.b=eb z'.b ∧ ex s'.x=ex z'.x) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      Function.Injective ex := by
  have ha : Function.Injective ea := by
    intro u v h
    have he := hc (hstep ⟨0,u,0,0⟩ ⟨0,v,0,0⟩ rfl h rfl rfl).1
    simpa [step,restrictedAction] using he
  have hb : Function.Injective eb := by
    intro u v h
    have he := hc (hstep ⟨0,0,u,0⟩ ⟨0,0,v,0⟩ rfl rfl h rfl).1
    simpa [step,restrictedAction] using he
  exact ⟨hc,ha,hb,restricted_strong_micro n hn ec ea eb ex hc ha hstep⟩

end ActualPlant
end Nightfall.GSP.Activation
