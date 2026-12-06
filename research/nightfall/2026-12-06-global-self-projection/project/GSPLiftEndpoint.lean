import GSPManuscriptExampleEndpoints
import GSPInitializationLift

namespace Nightfall.GSP.Manuscript
open Nightfall.GSP.Examples
open scoped BigOperators

section LiftCancellation
variable {J H V : Type} [Fintype J] [AddCommGroup V]

abbrev LocalLift (H V : Type) := V × (H → V)

def publicState (s : CancelState J (LocalLift H V)) : CancelState J V :=
  ⟨s.c.1,s.a.1,s.b.1,fun j=>(s.x j).1⟩

def liftLocal (v : V) (s : LocalLift H V) : LocalLift H V :=
  (v,fun h=>s.2 h+s.1)

def liftCancel (s : CancelState J (LocalLift H V)) : CancelState J (LocalLift H V) :=
  let t := cancelStep (publicState s)
  ⟨liftLocal t.c s.c,liftLocal t.a s.a,liftLocal t.b s.b,
    fun j=>liftLocal (t.x j) (s.x j)⟩

def liftSection (s : CancelState J V) : CancelState J (LocalLift H V) :=
  ⟨(s.c,0),(s.a,0),(s.b,0),fun j=>(s.x j,0)⟩

theorem public_lift_section (s : CancelState J V) :
    publicState (liftSection (H:=H) s)=s := by
  cases s
  rfl

theorem public_lift_commutes (s : CancelState J (LocalLift H V)) :
    publicState (liftCancel s)=cancelStep (publicState s) := rfl

theorem lift_cancel_trace (s : CancelState J (LocalLift H V)) (t : ℕ) :
    publicState (iterStep liftCancel s t)=iterStep cancelStep (publicState s) t :=
  iter_factor liftCancel cancelStep publicState public_lift_commutes s t

def undoLocal (v : V) (s : LocalLift H V) : LocalLift H V :=
  (v,fun h=>s.2 h-v)

def undoLiftCancel (s : CancelState J (LocalLift H V)) : CancelState J (LocalLift H V) :=
  let t := cancelInverse (publicState s)
  ⟨undoLocal t.c s.c,undoLocal t.a s.a,undoLocal t.b s.b,
    fun j=>undoLocal (t.x j) (s.x j)⟩

theorem public_undo (s : CancelState J (LocalLift H V)) :
    publicState (undoLiftCancel s)=cancelInverse (publicState s) := rfl

theorem lift_cancel_left_inverse :
    Function.LeftInverse (undoLiftCancel (J:=J) (H:=H) (V:=V)) liftCancel := by
  intro s
  unfold undoLiftCancel
  rw [public_lift_commutes,cancelInverse_step]
  apply CancelState.ext
  · simp [liftCancel,liftLocal,undoLocal,publicState]
  · simp [liftCancel,liftLocal,undoLocal,publicState]
  · simp [liftCancel,liftLocal,undoLocal,publicState]
  · funext j
    simp [liftCancel,liftLocal,undoLocal,publicState]

theorem lift_cancel_right_inverse :
    Function.RightInverse (undoLiftCancel (J:=J) (H:=H) (V:=V)) liftCancel := by
  intro s
  unfold liftCancel
  rw [public_undo,cancelStep_inverse]
  apply CancelState.ext
  · simp [undoLiftCancel,liftLocal,undoLocal,publicState]
  · simp [undoLiftCancel,liftLocal,undoLocal,publicState]
  · simp [undoLiftCancel,liftLocal,undoLocal,publicState]
  · funext j
    simp [undoLiftCancel,liftLocal,undoLocal,publicState]

theorem lift_cancel_bijective :
    Function.Bijective (liftCancel : CancelState J (LocalLift H V)→_) :=
  ⟨lift_cancel_left_inverse.injective,lift_cancel_right_inverse.surjective⟩

/-- The exact lifted plant of Corollary 5.3 has precisely the original
predictive classes, not a refinement of them by private coordinates. -/
theorem lift_cancel_predictive_iff (s z : CancelState J (LocalLift H V)) :
    (∀ t,(iterStep liftCancel s t).c.1=(iterStep liftCancel z t).c.1) ↔
      cancelLabel (publicState s)=cancelLabel (publicState z) := by
  rw [←cancel_predictive_iff]
  constructor <;> intro h t
  · have hs := congrArg CancelState.c (lift_cancel_trace s t)
    have hz := congrArg CancelState.c (lift_cancel_trace z t)
    exact hs.symm.trans ((h t).trans hz)
  · have hs := congrArg CancelState.c (lift_cancel_trace s t)
    have hz := congrArg CancelState.c (lift_cancel_trace z t)
    exact hs.trans ((h t).trans hz.symm)

/-- Strong labels need not be linear or injective on private registers.
Only the record and encoded successor commute. -/
def LiftFeasible {C A B : Type} {Z : J→Type}
    (ec : LocalLift H V→C) (ea : LocalLift H V→A) (eb : LocalLift H V→B)
    (ex : (j : J)→LocalLift H V→Z j) : Prop :=
  (∀ u v,ec u=ec v → u.1=v.1) ∧
  ∀ s t : CancelState J (LocalLift H V),
    ec s.c=ec t.c → ea s.a=ea t.a → eb s.b=eb t.b →
    (∀ j,ex j (s.x j)=ex j (t.x j)) →
    ec (liftCancel s).c=ec (liftCancel t).c ∧
    ea (liftCancel s).a=ea (liftCancel t).a ∧
    eb (liftCancel s).b=eb (liftCancel t).b ∧
    (∀ j,ex j ((liftCancel s).x j)=ex j ((liftCancel t).x j))

theorem lift_cancel_strong_public {C A B : Type} {Z : J→Type} [DecidableEq J]
    (ec : LocalLift H V→C) (ea : LocalLift H V→A) (eb : LocalLift H V→B)
    (ex : (j : J)→LocalLift H V→Z j) (h : LiftFeasible ec ea eb ex) :
    (∀ u v,ec u=ec v → u.1=v.1) ∧
    (∀ u v,ea u=ea v → u.1=v.1) ∧
    (∀ u v,eb u=eb v → u.1=v.1) ∧
    (∀ j u v,ex j u=ex j v → u.1=v.1) := by
  have ha : ∀ u v,ea u=ea v → u.1=v.1 := by
    intro u v he
    have hc := (h.2 ⟨0,u,0,fun _=>0⟩ ⟨0,v,0,fun _=>0⟩ rfl he rfl (fun _=>rfl)).1
    have hv := h.1 _ _ hc
    simpa [liftCancel,liftLocal,publicState,cancelStep] using hv
  have hb : ∀ u v,eb u=eb v → u.1=v.1 := by
    intro u v he
    have hc := (h.2 ⟨0,0,u,fun _=>0⟩ ⟨0,0,v,fun _=>0⟩ rfl rfl he (fun _=>rfl)).1
    have hv := h.1 _ _ hc
    simpa [liftCancel,liftLocal,publicState,cancelStep] using hv
  refine ⟨h.1,ha,hb,?_⟩
  intro j u v he
  let x : J→LocalLift H V := fun l=>if l=j then u else 0
  let y : J→LocalLift H V := fun l=>if l=j then v else 0
  have hx : ∀ l,ex l (x l)=ex l (y l) := by
    intro l
    by_cases hl : l=j
    · subst l; simpa [x,y] using he
    · simp [x,y,hl]
  have hs := (h.2 ⟨0,0,0,x⟩ ⟨0,0,0,y⟩ rfl rfl rfl hx).2.1
  have hv := ha _ _ hs
  simpa [liftCancel,liftLocal,publicState,cancelStep,x,y,apply_ite Prod.fst] using hv

theorem lift_public_attainment :
    LiftFeasible (Prod.fst : LocalLift H V→V) Prod.fst Prod.fst
      (fun _ : J=>Prod.fst) := by
  constructor
  · intro u v h; exact h
  · intro s t hc ha hb hx
    have he : publicState s=publicState t := by
      apply CancelState.ext
      · exact hc
      · exact ha
      · exact hb
      · exact funext hx
    have hh := congrArg cancelStep he
    change publicState (liftCancel s)=publicState (liftCancel t) at hh
    exact ⟨congrArg CancelState.c hh,congrArg CancelState.a hh,congrArg CancelState.b hh,
      fun j=>congrFun (congrArg CancelState.x hh) j⟩

end LiftCancellation

/-- Exact cardinalities, projected strong attainment, and arbitrary
strong-encoder lower bounds for the d-copy cancellation construction.
Weak and central bounds use the trace equivalence and the zero-private
section of the same plant. Cardinal units avoid logarithmic rounding. -/
theorem lifted_cancellation_53 {K : Type} [Field K] [Fintype K]
    (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d) :
    let J := Fin k
    let H := Fin (d-1)
    let V := Fin n→K
    let W := LocalLift H V
    let q := Fintype.card K
    Function.Bijective (liftCancel : CancelState J W→_) ∧
    (∀ s z : CancelState J W,
      (∀ t,(iterStep liftCancel s t).c.1=(iterStep liftCancel z t).c.1) ↔
        cancelLabel (publicState s)=cancelLabel (publicState z)) ∧
    Fintype.card W=q^(d*n) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J→Type) [∀ j,Fintype (Z j)]
      (ec : W→C) (ea : W→A) (eb : W→B) (ex : (j : J)→W→Z j),
      LiftFeasible ec ea eb ex →
      q^((k+3)*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    LiftFeasible (Prod.fst : W→V) Prod.fst Prod.fst (fun _ : J=>Prod.fst) := by
  classical
  dsimp only
  let J := Fin k
  let H := Fin (d-1)
  let V := Fin n→K
  let W := LocalLift H V
  let q := Fintype.card K
  have hV : Fintype.card V=q^n := by simp [V,q]
  refine ⟨lift_cancel_bijective,lift_cancel_predictive_iff,?_,?_,lift_public_attainment⟩
  · change Fintype.card (V×(H→V))=_
    rw [Fintype.card_prod,hV,Fintype.card_fun,hV,Fintype.card_fin,←pow_succ',←pow_mul]
    congr 1
    have h : d-1+1=d := by omega
    rw [h,Nat.mul_comm]
  · intro C A B _ _ _ Z _ ec ea eb ex h
    obtain ⟨hc,ha,hb,hx⟩ := lift_cancel_strong_public ec ea eb ex h
    have hc' : q^n≤Fintype.card C := by
      rw [←hV]
      apply Fintype.card_le_of_injective (fun v : V=>ec (v,0))
      exact fun u v he=>hc (u,0) (v,0) he
    have ha' : q^n≤Fintype.card A := by
      rw [←hV]
      apply Fintype.card_le_of_injective (fun v : V=>ea (v,0))
      exact fun u v he=>ha (u,0) (v,0) he
    have hb' : q^n≤Fintype.card B := by
      rw [←hV]
      apply Fintype.card_le_of_injective (fun v : V=>eb (v,0))
      exact fun u v he=>hb (u,0) (v,0) he
    have hx' : ∀ j,q^n≤Fintype.card (Z j) := by
      intro j
      rw [←hV]
      apply Fintype.card_le_of_injective (fun v : V=>ex j (v,0))
      exact fun u v he=>hx j (u,0) (v,0) he
    have hh := alphabet_product_lower (q^n) hx'
    rw [Fintype.card_fin] at hh
    have hpow : q^((k+3)*n)=q^n*q^n*q^n*(q^n)^k := by
      rw [show (k+3)*n=n+n+n+n*k by ring,pow_add,pow_add,pow_add,pow_mul q n k]
    rw [hpow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc' ha') hb') hh

end Nightfall.GSP.Manuscript
