import GSPQuotient

namespace Nightfall.GSP

open scoped BigOperators

/-- Complete finite record-word probabilities, including tick zero.
A word contains the required record before each declared action, and a
terminal record. Arbitrary real weights are sufficient for the identity;
stochastic kernels are the nonnegative, normalized special case. -/
noncomputable def wordLaw {A X O : Type} [Fintype X] [DecidableEq O]
    (K : A → X → X → ℝ) (out : X → O) :
    List (O × A) → O → X → ℝ
  | [], final, x => if out x = final then 1 else 0
  | (y, a) :: w, final, x =>
    if out x = y then ∑ x' : X, K a x x' * wordLaw K out w final x'
    else 0

/-- Sample the original next state at the representative then re-encode.
This recursion is exactly the push-forward kernel written before summing
over equal labels. All summation is ephemeral, not state memory. -/
noncomputable def repLaw {A X Z O : Type} [Fintype X] [DecidableEq O]
    (K : A → X → X → ℝ) (out : X → O) (e : X → Z) (r : Z → X) :
    List (O × A) → O → Z → ℝ
  | [], final, z => if out (r z) = final then 1 else 0
  | (y, a) :: w, final, z =>
    if out (r z) = y then
      ∑ x' : X, K a (r z) x' * repLaw K out e r w final (e x')
    else 0

/-- The inductive step of Theorems 3.4 and 3.8 for every finite controlled
record word, not just terminal marginal output distributions. -/
theorem representative_word_law {A X Z O : Type} [Fintype X] [DecidableEq O]
    (K : A → X → X → ℝ) (out : X → O) (e : X → Z) (r : Z → X)
    (hrep : ∀ w final x, wordLaw K out w final (r (e x)) =
      wordLaw K out w final x) :
    ∀ w final x, repLaw K out e r w final (e x) =
      wordLaw K out w final x := by
  intro w
  induction w with
  | nil =>
    intro final x
    exact hrep [] final x
  | cons ya w ih =>
    rcases ya with ⟨y, a⟩
    intro final x
    calc
      repLaw K out e r ((y,a) :: w) final (e x) =
          wordLaw K out ((y,a) :: w) final (r (e x)) := by
        simp only [repLaw, wordLaw, ih]
      _ = wordLaw K out ((y,a) :: w) final x := hrep _ _ _

/-- Contextual classes give representatives satisfying the full word-law
hypothesis, not an assumed stochastic lumpability condition. -/
theorem contextual_word_law {I A O : Type} [Fintype I] [DecidableEq I]
    {S : I → Type} [Fintype (Plant S)] [DecidableEq O]
    (K : A → Plant S → Plant S → ℝ) (out : Plant S → O) :
    let L : Plant S → (List (O × A) → O → ℝ) :=
      fun x w final => wordLaw K out w final x
    let E := LawEq L
    let hE := law_equivalence L
    ∃ r : (i : I) → Class E hE i → S i,
      (∀ i z, Quotient.mk (contextSetoid E hE i) (r i z) = z) ∧
      ∀ w final x,
        repLaw K out (classMap E hE) (fun z i => r i (z i))
          w final (classMap E hE x) = wordLaw K out w final x := by
  classical
  dsimp only
  let L : Plant S → (List (O × A) → O → ℝ) :=
    fun x w final => wordLaw K out w final x
  let E := LawEq L
  let hE := law_equivalence L
  have h : ∀ i (z : Class E hE i),
      ∃ x : S i, Quotient.mk (contextSetoid E hE i) x = z := by
    intro i z
    induction z using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  choose rep hrep using h
  refine ⟨rep, hrep, ?_⟩
  apply representative_word_law
  intro w final x
  have heq : E (fun i => rep i (classMap E hE x i)) x := by
    apply context_product I S E hE
    intro i
    exact Quotient.exact (hrep i (classMap E hE x i))
  exact congrFun (congrFun heq w) final

/-- When record-dependent actions are fixed by a transcript, the joint
probability is the word-law probability times its policy weight. The
identity below is the pointwise mechanism for randomized policies.
Normalization and the identification of the weight as a causal product
are separate from the algebraic transfer. -/
theorem policy_weight_transfer {H : Type} (p q weight : H → ℝ)
    (h : ∀ x, p x = q x) :
    ∀ x, weight x * p x = weight x * q x := by
  intro x
  rw [h x]

end Nightfall.GSP
