import GSPManuscriptStatementsC

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP

/-- An encoder whose fibers refine a setoid cannot have fewer labels
than the quotient, even if the encoder is not surjective. -/
theorem arbitrary_quotient_lower {X T : Type} [Finite T]
    (R : Setoid X) (e : X → T)
    (h : ∀ x y, e x = e y → R.r x y) :
    Nat.card (Quotient R) ≤ Nat.card T := by
  classical
  have hs : Function.Surjective (Quotient.mk R) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl⟩
  let r : Quotient R → X := fun q => Classical.choose (hs q)
  have hr : ∀ q, Quotient.mk R (r q) = q :=
    fun q => Classical.choose_spec (hs q)
  apply Nat.card_le_card_of_injective (fun q => e (r q))
  intro q q' he
  have hh := Quotient.sound (h (r q) (r q') he)
  rw [hr,hr] at hh
  exact hh

theorem interventional_41 : Interventional41 := by
  classical
  intro I _ _ S O _ _ A step out
  dsimp only [Interventional41] at *
  let obs : Plant S → Plant O := fun x i => out i (x i)
  let stepA := augmented step
  let E := TraceEq stepA obs
  let hE := trace_equivalence stepA obs
  let R := ContextEq E
  let Z := fun i => Class E hE i
  let enc := classMap E hE
  have ha := activation_relation I S A (Plant O) step obs
  have he : ∀ x y, E x y ↔ enc x = enc y := by
    intro x y
    exact (trace_product step obs x y).trans (classMap_eq E hE x y).symm
  have hstrong : Strong step obs R := ha.2.1
  have hmax : ∀ Q, Strong step obs Q → ∀ i u v, Q i u v → R i u v := ha.2.2
  have hs : ∀ i, Function.Surjective (Quotient.mk (contextSetoid E hE i)) := by
    intro i z
    induction z using Quotient.inductionOn with
    | _ x => exact ⟨x,rfl⟩
  let rep : (i : I) → Z i → S i := fun i z => Classical.choose (hs i z)
  have hr : ∀ i z, Quotient.mk (contextSetoid E hE i) (rep i z) = z :=
    fun i z => Classical.choose_spec (hs i z)
  have hrep : ∀ z : Plant Z, enc (fun i => rep i (z i)) = z := by
    intro z
    exact funext (fun i => hr i (z i))
  refine ⟨he,hstrong,hmax,?_,?_,?_,?_,?_⟩
  · letI : ∀ i, Fintype (Z i) := fun i => Fintype.ofFinite _
    letI : Fintype (Quotient (⟨E,hE⟩ : Setoid (Plant S))) := Fintype.ofFinite _
    change Nat.card (Quotient (⟨E,hE⟩ : Setoid (Plant S))) = ∏ i, Nat.card (Z i)
    rw [Nat.card_eq_fintype_card, active_alphabet_product step obs]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.card_eq_fintype_card]
  · intro T _ e predict hp
    apply arbitrary_quotient_lower (⟨E,hE⟩ : Setoid (Plant S)) e
    intro x y hxy w
    exact (hp x w).symm.trans
      ((congrArg (fun z => predict z w) hxy).trans (hp y w))
  · intro T _ e predict hp i
    apply arbitrary_quotient_lower (contextSetoid E hE i) (e i)
    intro u v huv b w
    have heq : (fun j => e j (Function.update b i u j)) =
        (fun j => e j (Function.update b i v j)) := by
      funext j
      by_cases hj : j=i
      · subst j
        simpa using huv
      · simp [Function.update_of_ne hj]
    exact (hp (Function.update b i u) w).symm.trans
      ((congrArg (fun z => predict z w) heq).trans
        (hp (Function.update b i v) w))
  · intro T _ e hp i
    apply arbitrary_quotient_lower (contextSetoid E hE i) (e i)
    exact fun u v huv => hmax _ hp i u v huv
  · let next := fun a (z : Plant Z) => enc (stepA a (fun i => rep i (z i)))
    let dec := fun i (z : Z i) => out i (rep i z)
    have hn : ∀ a x, next a (enc x) = enc (stepA a x) := by
      intro a x
      apply (he _ _).mp
      exact trace_after ((he _ _).mpr (hrep (enc x))) a
    have hd : ∀ x i, dec i (enc x i) = out i (x i) := by
      intro x i
      have h := ((he _ _).mpr (hrep (enc x))) []
      exact congrFun h i
    have hw : ∀ w x, run next w (enc x) = enc (run stepA w x) := by
      intro w
      induction w with
      | nil => intro x; rfl
      | cons a w ih =>
        intro x
        change run next w (next a (enc x)) = enc (run stepA w (stepA a x))
        rw [hn,ih]
    refine ⟨next,dec,hn,hd,?_⟩
    intro w x i
    rw [hw,hd]

theorem scalar_rank_42 : ScalarRank42 := by
  classical
  intro K I G A B _ _ _ _ C M group lam sep
  dsimp only
  refine ⟨Scalar.exact_intervention_architecture C M group lam sep,?_⟩
  apply Scalar.scalar_invariance_rank group lam _ _ sep
  intro b v hv
  unfold Scalar.scalarSpace at hv ⊢
  rw [Submodule.mem_sInf] at hv ⊢
  intro W hW
  exact hW.2 b v (hv W hW)

end Nightfall.GSP.Manuscript
