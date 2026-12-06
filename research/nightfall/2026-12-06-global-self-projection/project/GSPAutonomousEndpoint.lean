import GSPManuscriptControlledEndpoints

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information

noncomputable section

/-- Autonomous exact record realization (Theorem 3.4), with a dummy
unit action. Lower bound allows arbitrary centralized continuation
and nonsurjective finite encoders. Upper bound is an actual normalized
independent product transition on the original incoming graph. -/
theorem autonomous_record_34
    {I : Type} [Fintype I] [DecidableEq I] {S O : I → Type}
    [∀ i,Fintype (S i)] [∀ i,Nonempty (S i)]
    [∀ i,DecidableEq (S i)] [∀ i,DecidableEq (O i)]
    (K : (i : I) → Plant S → S i → ℝ) (out : (i : I) → S i → O i)
    (N : I → I → Prop)
    (h0 : ∀ i x u,0≤K i x u) (h1 : ∀ i x,∑ u,K i x u=1)
    (hgraph : ∀ i x y,(∀ j,N i j → x j=y j) → K i x=K i y) :
    let K0 := fun (_ : Unit) => K
    let L := fun x : Plant S => fun w final =>
      wordLaw (ProductKernel.joint K0) (fun x i=>out i (x i)) w final x
    let E := LawEq L
    let hE := law_equivalence L
    let Q := fun i=>Class E hE i
    ∀ [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)],
      (∀ (Z : I → Type) [∀ i,Fintype (Z i)]
        (enc : (i : I)→S i→Z i)
        (predict : Plant Z → List (Plant O×Unit) → Plant O → ℝ),
        (∀ x,predict (fun i=>enc i (x i))=L x) →
        ∀ i,Fintype.card (Q i)≤Fintype.card (Z i)) ∧
      (∃ r : (i : I)→Q i→S i,
        let e := fun i=>Quotient.mk (contextSetoid E hE i)
        let T := ProductKernel.reduced K0 e r
        let o := fun (z : Plant Q) i=>out i (r i (z i))
        (∀ i z,e i (r i z)=z) ∧
        (∀ i x,out i (r i (e i x))=out i x) ∧
        (∀ z z',0≤T () z z') ∧ (∀ z,∑ z',T () z z'=1) ∧
        (∀ z z',T () z z'=∏ i,sliceMass (e i)
          (K i (ProductKernel.representative r z)) (z' i)) ∧
        (∀ i z z',(∀ j,N i j → z j=z' j) →
          sliceMass (e i) (K i (ProductKernel.representative r z)) =
          sliceMass (e i) (K i (ProductKernel.representative r z'))) ∧
        (∀ w final x,wordLaw T o w final (classMap E hE x)=L x w final)) := by
  classical
  dsimp only
  intro _ _
  let K0 := fun (_ : Unit)=>K
  let L := fun x : Plant S=>fun w final=>
    wordLaw (ProductKernel.joint K0) (fun x i=>out i (x i)) w final x
  let E := LawEq L
  let hE := law_equivalence L
  let Q := fun i=>Class E hE i
  let e := fun i=>Quotient.mk (contextSetoid E hE i)
  have hs : ∀ i (z : Q i), ∃ x : S i,e i x=z := by
    intro i z
    induction z using Quotient.inductionOn with
    | _ x=>exact ⟨x,rfl⟩
  choose r hr using hs
  constructor
  · intro Z _ enc predict hp i
    apply Fintype.card_le_of_injective (fun z : Q i=>enc i (r i z))
    intro z z' he
    have h := local_fiber_refines L enc predict hp i (r i z) (r i z') he
    have heq : e i (r i z)=e i (r i z') := Quotient.sound h
    rwa [hr,hr] at heq
  · have he : ∀ x : Plant S,E (ProductKernel.representative r (ProductKernel.encode e x)) x := by
      intro x
      apply context_product I S E hE
      intro i
      exact Quotient.exact (hr i (e i (x i)))
    have hl : ∀ w final x,
        wordLaw (ProductKernel.joint K0) (fun x i=>out i (x i)) w final
          (ProductKernel.representative r (ProductKernel.encode e x))=
        wordLaw (ProductKernel.joint K0) (fun x i=>out i (x i)) w final x := by
      intro w final x
      exact congrFun (congrFun (he x) w) final
    refine ⟨r,hr,?_,ProductKernel.reduced_nonneg K0 e r (fun _=>h0) (),
      ProductKernel.reduced_total K0 e r (fun _=>h1) (),?_,?_,
      ProductKernel.weak_product_realization K0 (fun x i=>out i (x i)) e r hl⟩
    · intro i x
      let b : Plant S := fun j=>Classical.choice (inferInstance : Nonempty (S j))
      exact ProductKernel.local_record_from_context (ProductKernel.joint K0) out i _ _ b
        (Quotient.exact (hr i (e i x)))
    · intros; rfl
    · intro i z z' hz
      have he := hgraph i (ProductKernel.representative r z)
        (ProductKernel.representative r z') (fun j hj=>congrArg (r j) (hz j hj))
      rw [he]

end
end Nightfall.GSP.Manuscript
