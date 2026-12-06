import GSPManuscriptExampleEndpoints
import Mathlib.Data.ZMod.Basic

namespace Nightfall.GSP.RingExample
open scoped BigOperators
noncomputable section
abbrev F := ZMod 2
abbrev Local (n : ℕ) := (Fin n → F) × F
abbrev Reduced := F × F

def parity {n : ℕ} (x : Fin n → F) : F := ∑ j,x j
def localLabel {n : ℕ} (x : Local n) : Reduced := (parity x.1,x.2)
def localRep {n : ℕ} (hn : 0<n) (z : Reduced) : Local n :=
  (fun j=>if j=⟨0,hn⟩ then z.1 else 0,z.2)

theorem local_label_rep {n : ℕ} (hn : 0<n) (z : Reduced) :
    localLabel (localRep hn z)=z := by
  apply Prod.ext
  · simp [localLabel,localRep,parity]
  · rfl

section Network
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable (prev : I → I) (hn : 0<n)

def labels (x : I → Local n) : I → Reduced := fun i=>localLabel (x i)
def records (x : I → Local n) : I → F := fun i=>(x i).2
def reducedRecords (z : I → Reduced) : I → F := fun i=>(z i).2

/-- The manuscript's endogenous parity ring, with one freely chosen
local bit action at each node. Setting every action to zero gives the
passive network. The predecessor need not be a cycle for the argument. -/
def step (a : I → F) (x : I → Local n) : I → Local n :=
  fun i=> (fun j=>(x i).1 j + if j=⟨0,hn⟩ then (x i).2+a i else 0,
    parity (x i).1+(x (prev i)).2)
def reducedStep (a : I → F) (z : I → Reduced) : I → Reduced :=
  fun i=>((z i).1+(z i).2+a i,(z i).1+(z (prev i)).2)

theorem ring_label_commutes (a : I → F) (x : I → Local n) :
    labels (step prev hn a x)=reducedStep prev a (labels x) := by
  funext i
  apply Prod.ext
  · change (∑ j : Fin n, ((x i).1 j + if j=⟨0,hn⟩ then (x i).2+a i else 0)) =
      (∑ j,(x i).1 j)+(x i).2+a i
    rw [Finset.sum_add_distrib]
    simp [add_assoc]
  · rfl

theorem ring_run_commutes (w : List (I → F)) (x : I → Local n) :
    labels (run (step prev hn) w x)=run (reducedStep prev) w (labels x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [run]
    rw [ih,ring_label_commutes]

theorem ring_two_records (x y : I → Local n)
    (h0 : records x=records y)
    (h1 : records (step prev hn 0 x)=records (step prev hn 0 y)) :
    labels x=labels y := by
  funext i
  apply Prod.ext
  · have h := congrFun h1 i
    change parity (x i).1+(x (prev i)).2 =
      parity (y i).1+(y (prev i)).2 at h
    have he : (x (prev i)).2=(y (prev i)).2 := congrFun h0 (prev i)
    rw [he] at h
    exact add_right_cancel h
  · exact congrFun h0 i

theorem ring_trace_iff (x y : I → Local n) :
    (∀ w,records (run (step prev hn) w x)=records (run (step prev hn) w y)) ↔
      labels x=labels y := by
  constructor
  · intro h
    exact ring_two_records prev hn x y (h []) (h [0])
  · intro h w
    change reducedRecords (labels (run (step prev hn) w x)) =
      reducedRecords (labels (run (step prev hn) w y))
    rw [ring_run_commutes,ring_run_commutes,h]

/-- This is the passive lower bound too: only the empty and one-step
zero-action records enter the proof. -/
theorem ring_central_lower {T : Type} [Fintype T]
    (e : (I → Local n) → T) (read0 read1 : T → I → F)
    (h0 : ∀ x,read0 (e x)=records x)
    (h1 : ∀ x,read1 (e x)=records (step prev hn 0 x)) :
    4^Fintype.card I ≤ Fintype.card T := by
  classical
  let rep : (I → Reduced) → I → Local n := fun z i=>localRep hn (z i)
  have hr : ∀ z,labels (rep z)=z := by
    intro z
    funext i
    exact local_label_rep hn (z i)
  have hi : Function.Injective (fun z=>e (rep z)) := by
    intro z w h
    have hzero := (h0 (rep z)).symm.trans
      ((congrArg read0 h).trans (h0 (rep w)))
    have hone := (h1 (rep z)).symm.trans
      ((congrArg read1 h).trans (h1 (rep w)))
    have he := ring_two_records prev hn _ _ hzero hone
    rw [hr,hr] at he
    exact he
  have hc := Fintype.card_le_of_injective _ hi
  simpa [Reduced,Fintype.card_fun,Fintype.card_prod,ZMod.card] using hc

theorem ring_local_lower {Z : I → Type} [∀ i,Fintype (Z i)]
    (e : (i : I) → Local n → Z i)
    (read0 read1 : Plant Z → I → F)
    (h0 : ∀ x,read0 (fun i=>e i (x i))=records x)
    (h1 : ∀ x,read1 (fun i=>e i (x i))=records (step prev hn 0 x)) :
    ∀ i,4 ≤ Fintype.card (Z i) := by
  classical
  intro i
  have hi : Function.Injective (fun z : Reduced=>e i (localRep hn z)) := by
    intro z w h
    let x : I → Local n := Function.update (fun _=>0) i (localRep hn z)
    let y : I → Local n := Function.update (fun _=>0) i (localRep hn w)
    have he : (fun j=>e j (x j))=(fun j=>e j (y j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        simpa [x,y] using h
      · simp [x,y,Function.update_of_ne hj]
    have hz := (h0 x).symm.trans ((congrArg read0 he).trans (h0 y))
    have hw := (h1 x).symm.trans ((congrArg read1 he).trans (h1 y))
    have hh := congrFun (ring_two_records prev hn x y hz hw) i
    simpa [labels,x,y,local_label_rep] using hh
  have hc := Fintype.card_le_of_injective _ hi
  simpa [Reduced,Fintype.card_prod,ZMod.card] using hc

/-- Two records also suffice for an arbitrary exact homomorphic
realization, since the second can be read after a single update. -/
theorem ring_strong_lower {Z : I → Type} [∀ i,Fintype (Z i)]
    (e : (i : I) → Local n → Z i)
    (next : (I → F) → Plant Z → Plant Z) (out : Plant Z → I → F)
    (hnext : ∀ a x,next a (fun i=>e i (x i))=fun i=>e i (step prev hn a x i))
    (hout : ∀ x,out (fun i=>e i (x i))=records x) :
    ∀ i,4 ≤ Fintype.card (Z i) := by
  apply ring_local_lower prev hn e out (fun z=>out (next 0 z)) hout
  intro x
  rw [hnext,hout]

/-- One message bit suffices at each edge, in the actual reduced update.
The first coordinate depends only on the node and its local action. -/
def edgeRecv (own : Reduced) (msg a : F) : Reduced :=
  (own.1+own.2+a,own.1+msg)
theorem ring_edge_attainment (z : I → Reduced) (a : I → F) (i : I) :
    edgeRecv (z i) (z (prev i)).2 (a i)=reducedStep prev a z i := rfl

/-- A competing one-round message on the reduced states cannot collapse
the two possible record bits of the sender. This is an actual protocol
equation, not a supplied message-decoding premise. -/
theorem ring_edge_lower {W : Type} [Fintype W] (i : I) (hne : prev i≠i)
    (send : Reduced → W) (recv : Reduced → W → F → Reduced)
    (h : ∀ z a,recv (z i) (send (z (prev i))) (a i)=reducedStep prev a z i) :
    2 ≤ Fintype.card W := by
  classical
  have hpair : ∀ u v a,recv u (send v) a=(u.1+u.2+a,u.1+v.2) := by
    intro u v a
    let z : I → Reduced := Function.update (fun _=>u) (prev i) v
    have hown : z i=u := by simp [z,Function.update_of_ne (Ne.symm hne)]
    have hsend : z (prev i)=v := by simp [z]
    have he := h z (fun _=>a)
    change recv (z i) (send (z (prev i))) a =
      ((z i).1+(z i).2+a,(z i).1+(z (prev i)).2) at he
    rw [hown,hsend] at he
    exact he
  have hi : Function.Injective (fun b : F=>send (0,b)) := by
    intro b c he
    have hb := hpair (0,0) (0,b) 0
    have hc := hpair (0,0) (0,c) 0
    change send (0,b)=send (0,c) at he
    rw [he] at hb
    have hh := congrArg Prod.snd (hb.symm.trans hc)
    simpa using hh
  have hc := Fintype.card_le_of_injective _ hi
  simpa [F,ZMod.card] using hc

end Network

section Counts
variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ)

theorem ring_full_card :
    Fintype.card (I → Local n)=2^(Fintype.card I*(n+1)) := by
  calc
    Fintype.card (I → Local n) = (2^n*2)^Fintype.card I := by
      simp [Local,F,Fintype.card_fun,Fintype.card_prod,ZMod.card]
    _ = _ := by rw [←pow_succ,←pow_mul,Nat.mul_comm]

theorem ring_reduced_card :
    Fintype.card (I → Reduced)=2^(Fintype.card I*2) := by
  calc
    Fintype.card (I → Reduced) = 4^Fintype.card I := by
      simp [Reduced,F,Fintype.card_fun,Fintype.card_prod,ZMod.card]
    _ = _ := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,Nat.mul_comm]

theorem ring_cardinality_saving (hn : 1≤n) :
    Fintype.card (I → Local n)=Fintype.card (I → Reduced)*2^(Fintype.card I*(n-1)) := by
  rw [ring_full_card,ring_reduced_card]
  have h : n+1=2+(n-1) := by omega
  rw [h,Nat.mul_add,pow_add]

end Counts
end
end Nightfall.GSP.RingExample
