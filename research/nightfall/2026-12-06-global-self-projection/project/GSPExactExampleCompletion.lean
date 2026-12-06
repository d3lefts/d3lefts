import GSPLiftEndpoint
import GSPNoisyHistory

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Examples

/-- The zero-private-coordinate section transfers every hypothetical lifted
central or product encoder to the original cancellation plant. Together with
the public factor this proves both missing minima in Corollary 5.3. -/
theorem lifted_record_minima_53 {K : Type} [Field K] [Fintype K]
    (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d) :
    let J := Fin k
    let H := Fin (d-1)
    let V := Fin n→K
    let W := LocalLift H V
    let q := Fintype.card K
    (∀ (T : Type) [Fintype T] (e : CancelState J W→T) (pred : T→ℕ→V),
      (∀ s t,pred (e s) t=(iterStep liftCancel s t).c.1) →
      q^(2*n)≤Fintype.card T) ∧
    (∀ (C A B : Type) [Fintype C] [Fintype A] [Fintype B]
      (Z : J→Type) [∀ j,Fintype (Z j)]
      (ec : W→C) (ea : W→A) (eb : W→B) (ex : (j : J)→W→Z j)
      (pred : C→A→B→((j : J)→Z j)→ℕ→V),
      (∀ s t,pred (ec s.c) (ea s.a) (eb s.b) (fun j=>ex j (s.x j)) t=
        (iterStep liftCancel s t).c.1) →
      q^(3*n)≤Fintype.card C*Fintype.card A*Fintype.card B*∏ j,Fintype.card (Z j)) ∧
    (∀ (s : CancelState J W) t,
      (iterStep cancelLabelStep (cancelLabel (publicState s)) t).1=(iterStep liftCancel s t).c.1) ∧
    (∀ (s : CancelState J W) t,
      (iterStep cancelWeak (s.c.1,s.a.1,s.b.1) t).1=(iterStep liftCancel s t).c.1) ∧
    Fintype.card (V×V)=q^(2*n) ∧ Fintype.card (V×V×V)=q^(3*n) := by
  classical
  dsimp only
  let J := Fin k
  let H := Fin (d-1)
  let V := Fin n→K
  let W := LocalLift H V
  obtain ⟨hbij,hsurj,heq,hcentral,hcentatt,hweak,hweakatt,hstrong,hstratt,hc,hw,hs⟩ :=
    cancel_minima_52 K k n hk hn
  refine ⟨?_,?_,?_,?_,hc,hw⟩
  · intro T _ e pred hp
    apply hcentral T (fun s=>e (liftSection (H:=H) s)) pred
    intro s t
    rw [hp]
    have h := congrArg CancelState.c (lift_cancel_trace (liftSection (H:=H) s) t)
    rw [public_lift_section] at h
    exact h
  · intro C A B _ _ _ Z _ ec ea eb ex pred hp
    have h := hweak C A B Z
      (fun v=>ec (v,0)) (fun v=>ea (v,0)) (fun v=>eb (v,0))
      (fun j v=>ex j (v,0)) pred (fun s t=>by
        have he := hp (liftSection (H:=H) s) t
        have ht := congrArg CancelState.c (lift_cancel_trace (liftSection (H:=H) s) t)
        rw [public_lift_section] at ht
        exact he.trans ht)
    exact h.2.2.2
  · intro s t
    exact (hcentatt (publicState s) t).trans (congrArg CancelState.c (lift_cancel_trace s t)).symm
  · intro s t
    exact (hweakatt (publicState s) t).trans (congrArg CancelState.c (lift_cancel_trace s t)).symm

end Nightfall.GSP.Manuscript

namespace Nightfall.GSP.NoisyHistory
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.Noisy

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

/-- Exact all-history central minimum for the actual noisy cancellation
plant, with arbitrary deterministic encoders and arbitrary continuation. -/
theorem noisy_central_minimum {T : Type} [Fintype T]
    (η : ℝ) (hη : η<1/2) (e : Flat J n→T)
    (pred : T→List (V n×Unit)→V n→ℝ)
    (hp : ∀ s w final,pred (e s) w final=
      wordLaw (fun (_ : Unit)=>noisyLaw η) center w final s) :
    2^(2*n)≤Fintype.card T := by
  classical
  let r : V n×V n→Flat J n := fun p=>pack ⟨p.1,p.2,0,fun _=>0⟩
  have hr : ∀ p,central (r p)=p := by
    intro p
    apply Prod.ext <;> funext k <;> simp [r,central,center,localRegister,pack]
  have hi : Function.Injective (fun p=>e (r p)) := by
    intro p q he
    have hl : ∀ w final,wordLaw (fun (_ : Unit)=>noisyLaw η) center w final (r p)=
        wordLaw (fun (_ : Unit)=>noisyLaw η) center w final (r q) := by
      intro w final
      change e (r p)=e (r q) at he
      rw [←hp,←hp,he]
    have h := (record_law_iff η hη (r p) (r q)).mp hl
    simpa only [hr] using h
  have hc := Fintype.card_le_of_injective _ hi
  simpa [V,F,ZMod.card,Fintype.card_prod,Fintype.card_fun,show 2*n=n+n by omega,pow_add] using hc

/-- Same all-history lower bound for local encoders: center and two arms
must retain full labels even when subsequent processing is centralized.
No lower bound is imposed on the inactive branch labels. -/
theorem noisy_weak_minimum {Z : Node J→Type} [∀ i,Fintype (Z i)]
    (η : ℝ) (hη : η<1/2) (e : (i : Node J)→V n→Z i)
    (pred : Plant Z→List (V n×Unit)→V n→ℝ)
    (hp : ∀ s w final,pred (encode e s) w final=
      wordLaw (fun (_ : Unit)=>noisyLaw η) center w final s) :
    (Function.Injective (e .c)) ∧ (Function.Injective (e .a)) ∧
    (Function.Injective (e .b)) := by
  classical
  have force (s t : Flat J n) (he : encode e s=encode e t) :
      central s=central t := by
    apply (record_law_iff η hη s t).mp
    intro w final
    rw [←hp,←hp,he]
  constructor
  · intro u v he
    have h := force (single .c u) (single .c v) (same_encoded_single e .c u v he)
    funext k
    have hk := congrFun (congrArg Prod.fst h) k
    simpa [central,center,localRegister,single] using hk
  constructor
  · intro u v he
    have h := force (single .a u) (single .a v) (same_encoded_single e .a u v he)
    funext k
    have hk := congrFun (congrArg Prod.snd h) k
    simpa [central,center,localRegister,single,Pi.add_apply] using hk
  · intro u v he
    have h := force (single .b u) (single .b v) (same_encoded_single e .b u v he)
    funext k
    have hk := congrFun (congrArg Prod.snd h) k
    simpa [central,center,localRegister,single,Pi.add_apply] using hk

end Nightfall.GSP.NoisyHistory
