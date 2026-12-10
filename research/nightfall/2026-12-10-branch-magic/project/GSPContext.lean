import GSPStatements

namespace Nightfall.GSP

theorem context_product : ContextProductClaim := by
  intro I _ _ S E he x y h
  let mix (s : Finset I) : Plant S := fun j => if j ∈ s then y j else x j
  have hm : ∀ s : Finset I, E x (mix s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : mix ∅ = x := by
        funext j
        simp [mix]
      rw [hz]
      exact he.refl x
    | @insert i s hi ih =>
      have hu : Function.update (mix s) i (x i) = mix s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix, hi]
        · simp [Function.update_of_ne hj]
      have hv : Function.update (mix s) i (y i) = mix (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix]
        · simp [Function.update_of_ne hj, mix, hj]
      have hxy := h i (mix s)
      rw [hu, hv] at hxy
      exact he.trans ih hxy
  have hall : mix Finset.univ = y := by
    funext j
    simp [mix]
  simpa only [hall] using hm Finset.univ

theorem trace_equivalence {A X O : Type} (step : A → X → X)
    (out : X → O) : Equivalence (TraceEq step out) := by
  constructor
  · intro x w
    rfl
  · intro x y h w
    exact (h w).symm
  · intro x y z hxy hyz w
    exact (hxy w).trans (hyz w)

theorem trace_after {A X O : Type} {step : A → X → X}
    {out : X → O} {x y : X} (h : TraceEq step out x y) (a : A) :
    TraceEq step out (step a x) (step a y) := by
  intro w
  exact h (a :: w)

theorem trace_product {I : Type} [Fintype I] [DecidableEq I]
    {S : I → Type} {A O : Type} (step : A → Plant S → Plant S)
    (out : Plant S → O) (x y : Plant S) :
    TraceEq (augmented step) out x y ↔
      ProductRel (ContextEq (TraceEq (augmented step) out)) x y := by
  constructor
  · intro h i b
    exact trace_after h (.inr (i, b))
  · intro h
    exact context_product I S _ (trace_equivalence _ _) x y h

theorem strong_trace {I : Type} [DecidableEq I] {S : I → Type}
    {A O : Type} (step : A → Plant S → Plant S) (out : Plant S → O)
    (R : (i : I) → S i → S i → Prop) (hR : Strong step out R)
    (x y : Plant S) (hxy : ProductRel R x y) :
    TraceEq (augmented step) out x y := by
  have hstep : ∀ a x y, ProductRel R x y →
      ProductRel R (augmented step a x) (augmented step a y) := by
    intro a x y h
    cases a with
    | inl a => exact hR.2.2 a x y h
    | inr ib =>
      rcases ib with ⟨i, b⟩
      intro j
      by_cases hj : j = i
      · subst j
        simpa [augmented] using h i
      · simpa [augmented, Function.update_of_ne hj] using (hR.1 j).refl (b j)
  have hw : ∀ w : List (Sum A (I × Plant S)), ∀ x y,
      ProductRel R x y →
      ProductRel R (run (augmented step) w x) (run (augmented step) w y) := by
    intro w
    induction w with
    | nil =>
      intro x y h
      exact h
    | cons a w ih =>
      intro x y h
      exact ih _ _ (hstep a x y h)
  intro w
  exact hR.2.1 _ _ (hw w x y hxy)

theorem activation_relation : ActivationRelationClaim := by
  intro I _ _ S A O step out
  dsimp only
  let E := TraceEq (augmented step) out
  have he : Equivalence E := trace_equivalence _ _
  refine ⟨trace_product step out, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      constructor
      · intro u b
        exact he.refl _
      · intro u v h b
        exact he.symm (h b)
      · intro u v z huv hvz b
        exact he.trans (huv b) (hvz b)
    · intro x y h
      exact ((trace_product step out x y).2 h) []
    · intro a x y h
      have hxy := (trace_product step out x y).2 h
      have hnext := trace_after hxy (.inl a)
      exact (trace_product step out (step a x) (step a y)).1 hnext
  · intro Q hQ i u v huv b
    apply strong_trace step out Q hQ
    intro j
    by_cases hj : j = i
    · subst j
      simpa using huv
    · simpa [Function.update_of_ne hj] using (hQ.1 j).refl (b j)

end Nightfall.GSP
