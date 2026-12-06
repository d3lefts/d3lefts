import GSPManuscriptStatementsC

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information

noncomputable section

theorem causal_law_factor {A S O : Type} [Fintype S] [DecidableEq O]
    (K : A → S → S → ℝ) (out : S → O)
    (policy : List (O × A) → O → A → ℝ) :
    ∀ w past final x,
      causalLaw K out policy past w final x =
        causalWeight policy past w * wordLaw K out w final x := by
  intro w
  induction w with
  | nil => intros; simp [causalLaw,causalWeight,wordLaw]
  | cons oa w ih =>
    rcases oa with ⟨o,a⟩
    intro past final x
    simp only [causalLaw,causalWeight,wordLaw]
    split_ifs with h
    · simp_rw [ih]
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    · ring

theorem controlled_context_38 : ControlledContext38 := by
  classical
  intro I _ _ S U O _ _ _ _ K out N hK hnorm hgraph
  dsimp only
  intro _ _
  let L := ControlledLaw K out
  let E := LawEq L
  let hE := law_equivalence L
  let Q := fun i => Class E hE i
  let e := fun i => Quotient.mk (contextSetoid E hE i)
  constructor
  · intro Z _ enc predict hs hp i
    exact card_context_le L enc predict hp hs i
  · have hs : ∀ i (z : Q i), ∃ x : S i,e i x=z := by
      intro i z
      induction z using Quotient.inductionOn with
      | _ x => exact ⟨x,rfl⟩
    choose r hr using hs
    have he : ∀ x : Plant S,E (ProductKernel.representative r (ProductKernel.encode e x)) x := by
      intro x
      apply context_product I S E hE
      intro i
      exact Quotient.exact (hr i (e i (x i)))
    have hl : ∀ w final x,
        wordLaw (ProductKernel.joint K) (fun x i => out i (x i)) w final
          (ProductKernel.representative r (ProductKernel.encode e x)) =
        wordLaw (ProductKernel.joint K) (fun x i => out i (x i)) w final x := by
      intro w final x
      exact congrFun (congrFun (he x) w) final
    have hw := ProductKernel.weak_product_realization K (fun x i => out i (x i)) e r hl
    refine ⟨r,hr,?_,ProductKernel.reduced_nonneg K e r hK,
      ProductKernel.reduced_total K e r hnorm,?_,?_,hw,?_⟩
    · intro i x
      let b : Plant S := fun j => Classical.choice (inferInstance : Nonempty (S j))
      exact ProductKernel.local_record_from_context (ProductKernel.joint K) out i _ _ b
        (Quotient.exact (hr i (e i x)))
    · intros; rfl
    · intro i a a' z z' ha hz
      exact ProductKernel.reduced_graph K N hgraph e r i a a' z z' ha hz
    · intro R _ mass policy hp hp1 w final x
      apply Finset.sum_congr rfl
      intro seed hseed
      rw [causal_law_factor,causal_law_factor,hw w final x]

theorem active_completeness_41 : ActiveCompleteness41 := by
  classical
  intro I _ _ S A O step out
  dsimp only
  intro _ _
  let E := TraceEq (augmented step) out
  let hE := trace_equivalence (augmented step) out
  let R := ContextEq E
  let Q := fun i => Class E hE i
  let C := Quotient (⟨E,hE⟩ : Setoid (Plant S))
  obtain ⟨hprod,hstrong,hmax⟩ := activation_relation I S A O step out
  refine ⟨hprod,hstrong,hmax,active_alphabet_product step out,?_,?_,?_⟩
  · intro Z _ e predict hs hp
    let rep : Z → Plant S := fun z => Classical.choose (hs z)
    have hr : ∀ z,e (rep z)=z := fun z => Classical.choose_spec (hs z)
    apply Fintype.card_le_of_surjective (fun z => (Quotient.mk (⟨E,hE⟩ : Setoid (Plant S)) (rep z) : C))
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      refine ⟨e x,Quotient.sound ?_⟩
      intro w
      rw [←hp,←hp,hr]
  · intro Z _ e predict hs hp i
    exact card_context_le (fun x w => out (run (augmented step) w x)) e predict
      (fun x => funext (hp x)) hs i
  · let rep : Plant Q → Plant S := fun z => Classical.choose (classMap_surjective E hE z)
    have hr : ∀ z,classMap E hE (rep z)=z := fun z => Classical.choose_spec (classMap_surjective E hE z)
    refine ⟨fun a z => classMap E hE (augmented step a (rep z)),fun z => out (rep z),?_,?_⟩
    · intro a x
      apply (classMap_eq E hE _ _).mpr
      apply (hprod _ _).mp
      apply trace_after
      exact (hprod _ _).mpr ((classMap_eq E hE _ _).mp (hr _))
    · intro x
      exact ((hprod _ _).mpr ((classMap_eq E hE _ _).mp (hr _))) []

theorem embedded_realization_81 : EmbeddedRealization81 := by
  classical
  intro I _ _ S U O step out N hgraph
  dsimp only
  intro _
  let o := fun (x : Plant S) i => out i (x i)
  obtain ⟨r,hr,hw⟩ := contextual_realization step o
  refine ⟨r,hr,?_,hw,?_⟩
  · intro i a a' z z' ha hz
    exact weak_graph N step _ r hgraph i a a' z z' ha hz
  · intro G ctrl x g t
    apply Feedback.embedded_feedback
    intro w
    exact (hw w x).symm

end
end Nightfall.GSP.Manuscript
