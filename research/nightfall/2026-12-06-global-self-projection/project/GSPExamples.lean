import GSPCore

namespace Nightfall.GSP.Examples

open scoped BigOperators

section Cancellation

variable {J V : Type} [Fintype J] [AddCommGroup V]

@[ext] structure CancelState (J V : Type) where
  c : V
  a : V
  b : V
  x : J → V

def cancelStep (s : CancelState J V) : CancelState J V :=
  ⟨s.c+s.a+s.b,s.a+∑ j,s.x j,s.b-∑ j,s.x j,fun j => s.x j+s.c⟩

def cancelLabel (s : CancelState J V) : V×V := (s.c,s.a+s.b)

def cancelLabelStep (p : V×V) : V×V := (p.1+p.2,p.2)

theorem cancelLabel_commutes (s : CancelState J V) :
    cancelLabel (cancelStep s)=cancelLabelStep (cancelLabel s) := by
  apply Prod.ext <;> simp [cancelLabel,cancelLabelStep,cancelStep] <;> abel

def iterStep {T : Type} (f : T → T) (s : T) : ℕ → T
  | 0 => s
  | t+1 => f (iterStep f s t)

theorem iter_factor {T U : Type} (f : T → T) (g : U → U) (e : T → U)
    (h : ∀ x,e (f x)=g (e x)) (s : T) (t : ℕ) :
    e (iterStep f s t)=iterStep g (e s) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterStep,h,ih]

/-- The central record equivalence is exactly equality of (c,a+b),
not merely an upper bound obtained from a proposed reduced state. -/
theorem cancel_predictive_iff (s z : CancelState J V) :
    (∀ t,(iterStep cancelStep s t).c=(iterStep cancelStep z t).c) ↔
      cancelLabel s=cancelLabel z := by
  constructor
  · intro h
    have hc := h 0
    have ha := h 1
    change s.c=z.c at hc
    change s.c+s.a+s.b=z.c+z.a+z.b at ha
    apply Prod.ext
    · exact hc
    · change s.a+s.b=z.a+z.b
      rw [hc] at ha
      exact add_left_cancel (by simpa only [add_assoc] using ha)
  · intro h t
    have hs := iter_factor cancelStep cancelLabelStep cancelLabel cancelLabel_commutes s t
    have hz := iter_factor cancelStep cancelLabelStep cancelLabel cancelLabel_commutes z t
    rw [h,←hz] at hs
    exact congrArg Prod.fst hs

/-- Weak local realization: retain c,a,b, hold branch labels fixed, omit
all x registers. The resulting c trajectory agrees although a,b differ. -/
def cancelWeak (p : V×V×V) : V×V×V :=
  (p.1+p.2.1+p.2.2,p.2.1,p.2.2)

def cancelWeakLabel (p : V×V×V) : V×V := (p.1,p.2.1+p.2.2)

theorem cancelWeak_commutes (p : V×V×V) :
    cancelWeakLabel (cancelWeak p)=cancelLabelStep (cancelWeakLabel p) := by
  apply Prod.ext <;> simp [cancelWeakLabel,cancelWeak,cancelLabelStep] <;> abel

theorem cancelWeak_exact (s : CancelState J V) (t : ℕ) :
    (iterStep cancelWeak (s.c,s.a,s.b) t).1=(iterStep cancelStep s t).c := by
  have h := iter_factor cancelWeak cancelLabelStep cancelWeakLabel cancelWeak_commutes
    (s.c,s.a,s.b) t
  have h' := iter_factor cancelStep cancelLabelStep cancelLabel cancelLabel_commutes s t
  change cancelWeakLabel (iterStep cancelWeak (s.c,s.a,s.b) t) =
    iterStep cancelLabelStep (cancelLabel s) t at h
  have hh := congrArg (fun p : V × V => p.1) (h.trans h'.symm)
  exact hh

/-- Strong encoders must preserve the actual encoded successor. All
label maps are arbitrary, with no linearity assumed. -/
def CancelFeasible {C A B : Type} {Z : J → Type}
    (ec : V → C) (ea : V → A) (eb : V → B)
    (ex : (j : J) → V → Z j) : Prop :=
  (∀ x y,ec x=ec y → x=y) ∧
  ∀ s t : CancelState J V,
    ec s.c=ec t.c → ea s.a=ea t.a → eb s.b=eb t.b →
    (∀ j,ex j (s.x j)=ex j (t.x j)) →
    ec (cancelStep s).c=ec (cancelStep t).c ∧
    ea (cancelStep s).a=ea (cancelStep t).a ∧
    eb (cancelStep s).b=eb (cancelStep t).b ∧
    (∀ j,ex j ((cancelStep s).x j)=ex j ((cancelStep t).x j))

/-- Arbitrary nonlinear strong encoding is necessarily injective at
every node of the actual cancellation network, by one-coordinate
variation and exact encoded successor agreement. -/
theorem cancel_strong_injective {C A B : Type} {Z : J → Type}
    [DecidableEq J] (ec : V → C) (ea : V → A) (eb : V → B)
    (ex : (j : J) → V → Z j) (h : CancelFeasible ec ea eb ex) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb ∧
      ∀ j,Function.Injective (ex j) := by
  have ha : Function.Injective ea := by
    intro u v he
    have hc := (h.2 ⟨0,u,0,fun _ => 0⟩ ⟨0,v,0,fun _ => 0⟩ rfl he rfl (fun _ => rfl)).1
    apply h.1
    simpa [cancelStep] using hc
  have hb : Function.Injective eb := by
    intro u v he
    have hc := (h.2 ⟨0,0,u,fun _ => 0⟩ ⟨0,0,v,fun _ => 0⟩ rfl rfl he (fun _ => rfl)).1
    apply h.1
    simpa [cancelStep] using hc
  refine ⟨h.1,ha,hb,?_⟩
  intro j u v he
  let x : J → V := fun l => if l=j then u else 0
  let y : J → V := fun l => if l=j then v else 0
  have hx : ∀ l,ex l (x l)=ex l (y l) := by
    intro l
    by_cases hl : l=j
    · subst l; simpa [x,y] using he
    · simp [x,y,hl]
  have hs := (h.2 ⟨0,0,0,x⟩ ⟨0,0,0,y⟩ rfl rfl rfl hx).2.1
  have hs' := ha hs
  simpa [cancelStep,x,y] using hs'

/-- Any weak initial local encoding must distinguish the c,a,b
registers individually. The statement allows centralized continuation. -/
theorem cancel_weak_necessary {C A B : Type} {Z : J → Type}
    (ec : V → C) (ea : V → A) (eb : V → B)
    (ex : (j : J) → V → Z j)
    (pred : C → A → B → ((j : J) → Z j) → ℕ → V)
    (h : ∀ s t,pred (ec s.c) (ea s.a) (eb s.b) (fun j => ex j (s.x j)) t=
      (iterStep cancelStep s t).c) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb := by
  constructor
  · intro u v he
    have hu := h ⟨u,0,0,fun _ => 0⟩ 0
    have hv := h ⟨v,0,0,fun _ => 0⟩ 0
    rw [he] at hu
    exact hu.symm.trans hv
  · constructor
    · intro u v he
      have hu := h ⟨0,u,0,fun _ => 0⟩ 1
      have hv := h ⟨0,v,0,fun _ => 0⟩ 1
      rw [he] at hu
      simpa [iterStep,cancelStep] using hu.symm.trans hv
    · intro u v he
      have hu := h ⟨0,0,u,fun _ => 0⟩ 1
      have hv := h ⟨0,0,v,fun _ => 0⟩ 1
      rw [he] at hu
      simpa [iterStep,cancelStep] using hu.symm.trans hv

/-- The nilpotent perturbation of identity in Theorem 5.2. -/
def cancelN (s : CancelState J V) : CancelState J V :=
  ⟨s.a+s.b,∑ j,s.x j,-∑ j,s.x j,fun _ => s.c⟩

theorem cancelN_two (s : CancelState J V) :
    cancelN (cancelN s)=
      (⟨0,Fintype.card J • s.c,-(Fintype.card J • s.c),fun _ => s.a+s.b⟩ : CancelState J V) := by
  apply CancelState.ext <;> simp [cancelN]

theorem cancelN_three (s : CancelState J V) :
    cancelN (cancelN (cancelN s))=
      (⟨0,Fintype.card J • (s.a+s.b),-(Fintype.card J • (s.a+s.b)),fun _ => 0⟩ : CancelState J V) := by
  rw [cancelN_two]
  apply CancelState.ext <;> simp [cancelN]

theorem cancelN_four (s : CancelState J V) :
    cancelN (cancelN (cancelN (cancelN s)))=
      (⟨0,0,0,fun _ => 0⟩ : CancelState J V) := by
  rw [cancelN_three]
  apply CancelState.ext <;> simp [cancelN]

/-- Direct inverse (valid in every characteristic, including when
the branch count vanishes in the field). -/
def cancelInverse (s : CancelState J V) : CancelState J V :=
  let c := s.c-s.a-s.b
  let x := fun j => s.x j-c
  ⟨c,s.a-∑ j,x j,s.b+∑ j,x j,x⟩

theorem cancelInverse_step (s : CancelState J V) :
    cancelInverse (cancelStep s)=s := by
  have hc : s.c+s.a+s.b-(s.a+∑ j,s.x j)-(s.b-∑ j,s.x j)=s.c := by abel
  have hx : ∀ j,s.x j+s.c-s.c=s.x j := by intro j; abel
  apply CancelState.ext
  · exact hc
  · simp [cancelInverse,cancelStep,hc,hx]
  · simp [cancelInverse,cancelStep,hc,hx]
  · funext j
    simp [cancelInverse,cancelStep,hc,hx]

theorem cancelStep_inverse (s : CancelState J V) :
    cancelStep (cancelInverse s)=s := by
  let C := s.c-s.a-s.b
  let X := fun j => s.x j-C
  change cancelStep ⟨C,s.a-∑ j,X j,s.b+∑ j,X j,X⟩=s
  apply CancelState.ext
  · simp [cancelStep,C]; abel
  · simp [cancelStep] <;> abel
  · simp [cancelStep] <;> abel
  · funext j
    simp [cancelStep,X]

theorem cancel_bijective :
    Function.Bijective (cancelStep : CancelState J V → CancelState J V) :=
  ⟨Function.LeftInverse.injective cancelInverse_step,
    Function.RightInverse.surjective cancelStep_inverse⟩

end Cancellation

section Star

variable {J V : Type} [Fintype J] [AddCommGroup V]

@[ext] structure StarState (J V : Type) where
  c : V
  a : J → V

def starStep (s : StarState J V) : StarState J V :=
  ⟨s.c+∑ j,s.a j,fun j => s.a j+s.c⟩

def starLabel (s : StarState J V) : V×V := (s.c,∑ j,s.a j)

theorem starLabel_commutes
    (heven : ∀ c : V,Fintype.card J • c=0) (s : StarState J V) :
    starLabel (starStep s)=cancelLabelStep (starLabel s) := by
  apply Prod.ext
  · rfl
  · simp [starLabel,starStep,cancelLabelStep,Finset.sum_add_distrib,heven]

theorem star_predictive_iff
    (heven : ∀ c : V,Fintype.card J • c=0) (s z : StarState J V) :
    (∀ t,(iterStep starStep s t).c=(iterStep starStep z t).c) ↔
      starLabel s=starLabel z := by
  constructor
  · intro h
    have hc := h 0
    have hu := h 1
    change s.c=z.c at hc
    change s.c+∑ j,s.a j=z.c+∑ j,z.a j at hu
    apply Prod.ext
    · exact hc
    · rw [hc] at hu
      exact add_left_cancel hu
  · intro h t
    have hs := iter_factor starStep cancelLabelStep starLabel
      (starLabel_commutes heven) s t
    have hz := iter_factor starStep cancelLabelStep starLabel
      (starLabel_commutes heven) z t
    rw [h,←hz] at hs
    exact congrArg Prod.fst hs

theorem star_two
    (heven : ∀ c : V,Fintype.card J • c=0)
    (hchar : ∀ c : V,c+c=0) (s : StarState J V) :
    starStep (starStep s)=⟨s.c,fun j => s.a j+∑ l,s.a l⟩ := by
  apply StarState.ext
  · simp [starStep,Finset.sum_add_distrib,heven,add_assoc,hchar]
  · funext j
    simp [starStep]
    calc
      _ = s.a j+(s.c+s.c)+∑ l,s.a l := by abel
      _ = _ := by simp [hchar]

theorem star_four
    (heven : ∀ c : V,Fintype.card J • c=0)
    (hchar : ∀ c : V,c+c=0) (s : StarState J V) :
    starStep (starStep (starStep (starStep s)))=s := by
  rw [star_two heven hchar,star_two heven hchar]
  apply StarState.ext
  · rfl
  · funext j
    simp [Finset.sum_add_distrib,heven,add_assoc,hchar]

theorem star_weak_necessary [DecidableEq J] {C : Type} {Z : J → Type}
    (ec : V → C) (ea : (j : J) → V → Z j)
    (pred : C → ((j : J) → Z j) → ℕ → V)
    (h : ∀ s t,pred (ec s.c) (fun j => ea j (s.a j)) t=
      (iterStep starStep s t).c) :
    Function.Injective ec ∧ ∀ j,Function.Injective (ea j) := by
  constructor
  · intro u v he
    have hu := h ⟨u,fun _ => 0⟩ 0
    have hv := h ⟨v,fun _ => 0⟩ 0
    rw [he] at hu
    exact hu.symm.trans hv
  · intro j u v he
    let a : J → V := fun l => if l=j then u else 0
    let b : J → V := fun l => if l=j then v else 0
    have hab : (fun l => ea l (a l))=(fun l => ea l (b l)) := by
      funext l
      by_cases hl : l=j
      · subst l; simpa [a,b] using he
      · simp [a,b,hl]
    have hu := h ⟨0,a⟩ 1
    have hv := h ⟨0,b⟩ 1
    rw [hab] at hu
    simpa [iterStep,starStep,a,b] using hu.symm.trans hv

/-- Sharp finite block-success counting, after all other registers
and independent random seeds are fixed. The correct-input set
injects into the sender alphabet. -/
theorem correct_inputs_le {U Z : Type} [Fintype U] [Fintype Z]
    [DecidableEq U] (encode : U → Z) (guess : Z → U) :
    (Finset.univ.filter (fun u => guess (encode u)=u)).card≤Fintype.card Z := by
  classical
  let good := Finset.univ.filter (fun u => guess (encode u)=u)
  have hinj : Function.Injective (fun u : ↥good => encode u.val) := by
    intro u v he
    apply Subtype.ext
    have hu := (Finset.mem_filter.mp u.property).2
    have hv := (Finset.mem_filter.mp v.property).2
    change encode u.val = encode v.val at he
    rw [he] at hu
    exact hu.symm.trans hv
  change good.card ≤ Fintype.card Z
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective _ hinj

theorem correct_probability_le {U Z : Type} [Fintype U] [Fintype Z]
    [DecidableEq U] [Nonempty U] (encode : U → Z) (guess : Z → U) :
    ((Finset.univ.filter (fun u => guess (encode u)=u)).card : ℝ) /
      Fintype.card U ≤ (Fintype.card Z : ℝ)/Fintype.card U := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast correct_inputs_le encode guess

end Star

section BinaryNonlinear

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

@[ext] structure NonlinearState (V : Type) where
  c : V
  a : V
  b : ZMod 2

def nonlinearStep (s : NonlinearState V) : NonlinearState V :=
  ⟨s.c+s.b • s.a,s.a,s.b⟩

def nonlinearLabel (s : NonlinearState V) : V×V := (s.c,s.b • s.a)

theorem nonlinear_two (s : NonlinearState V) :
    nonlinearStep (nonlinearStep s)=s := by
  apply NonlinearState.ext
  · change s.c+s.b • s.a+s.b • s.a=s.c
    have h : s.b • s.a+s.b • s.a=0 := by
      rw [←add_smul]
      have hz (b : ZMod 2) : b+b=0 := by fin_cases b <;> rfl
      have he : s.b+s.b=0 := hz s.b
      rw [he,zero_smul]
    rw [add_assoc,h,add_zero]
  · rfl
  · rfl

theorem nonlinearLabel_commutes (s : NonlinearState V) :
    nonlinearLabel (nonlinearStep s)=cancelLabelStep (nonlinearLabel s) := rfl

theorem nonlinear_predictive_iff (s z : NonlinearState V) :
    (∀ t,(iterStep nonlinearStep s t).c=(iterStep nonlinearStep z t).c) ↔
      nonlinearLabel s=nonlinearLabel z := by
  constructor
  · intro h
    have hc := h 0
    have h1 := h 1
    change s.c=z.c at hc
    change s.c+s.b • s.a=z.c+z.b • z.a at h1
    rw [hc] at h1
    exact Prod.ext hc (add_left_cancel h1)
  · intro h t
    have hs := iter_factor nonlinearStep cancelLabelStep nonlinearLabel
      nonlinearLabel_commutes s t
    have hz := iter_factor nonlinearStep cancelLabelStep nonlinearLabel
      nonlinearLabel_commutes z t
    rw [h,←hz] at hs
    exact congrArg Prod.fst hs

theorem nonlinear_local_necessary {C A B : Type} (v : V) (hv : v≠0)
    (ec : V → C) (ea : V → A) (eb : ZMod 2 → B)
    (pred : C → A → B → ℕ → V)
    (h : ∀ s t,pred (ec s.c) (ea s.a) (eb s.b) t=
      (iterStep nonlinearStep s t).c) :
    Function.Injective ec ∧ Function.Injective ea ∧ Function.Injective eb := by
  refine ⟨?_,?_,?_⟩
  · intro u w he
    have hu := h ⟨u,0,0⟩ 0
    have hw := h ⟨w,0,0⟩ 0
    rw [he] at hu
    exact hu.symm.trans hw
  · intro u w he
    have hu := h ⟨0,u,1⟩ 1
    have hw := h ⟨0,w,1⟩ 1
    rw [he] at hu
    simpa [iterStep,nonlinearStep] using hu.symm.trans hw
  · intro u w he
    have hu := h ⟨0,v,u⟩ 1
    have hw := h ⟨0,v,w⟩ 1
    rw [he] at hu
    have hval : u • v=w • v := by
      simpa [iterStep,nonlinearStep] using hu.symm.trans hw
    by_contra hne
    have hz : (u-w) • v=0 := by rw [sub_smul,hval,sub_self]
    exact hv ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

end BinaryNonlinear

end Nightfall.GSP.Examples
