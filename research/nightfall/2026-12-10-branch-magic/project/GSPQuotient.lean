import GSPContext

namespace Nightfall.GSP

universe u

/-- Equality of any specified record-law table (the codomain may be a
function space over words and actions). -/
def LawEq {X L : Type} (law : X → L) (x y : X) : Prop :=
  law x = law y

theorem law_equivalence {X L : Type} (law : X → L) :
    Equivalence (LawEq law) := by
  constructor
  · intro x
    rfl
  · intro x y h
    exact h.symm
  · intro x y z hxy hyz
    exact hxy.trans hyz

def contextSetoid {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (hE : Equivalence E) (i : I) :
    Setoid (S i) where
  r := ContextEq E i
  iseqv := by
    constructor
    · intro x b
      exact hE.refl _
    · intro x y h b
      exact hE.symm (h b)
    · intro x y z hxy hyz b
      exact hE.trans (hxy b) (hyz b)

abbrev Class {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (hE : Equivalence E) (i : I) :=
  Quotient (contextSetoid E hE i)

def classMap {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (hE : Equivalence E)
    (x : Plant S) : (i : I) → Class E hE i :=
  fun i => Quotient.mk (contextSetoid E hE i) (x i)

theorem classMap_surjective {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (hE : Equivalence E) :
    Function.Surjective (classMap E hE) := by
  classical
  intro z
  have h : ∀ i, ∃ x : S i, Quotient.mk (contextSetoid E hE i) x = z i := by
    intro i
    induction z i using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  choose x hx using h
  exact ⟨x, funext hx⟩

theorem classMap_eq {I : Type} [DecidableEq I] {S : I → Type}
    (E : Plant S → Plant S → Prop) (hE : Equivalence E) (x y : Plant S) :
    classMap E hE x = classMap E hE y ↔
      ProductRel (ContextEq E) x y := by
  constructor
  · intro h i
    exact Quotient.exact (congrFun h i)
  · intro h
    funext i
    exact Quotient.sound (h i)

/-- The lower bound does not require a local continuation, nor does it
require the encoder to be linear. -/
theorem local_fiber_refines {I : Type} [DecidableEq I]
    {S Z : I → Type} {L : Type} (law : Plant S → L)
    (enc : (i : I) → S i → Z i) (predict : Plant Z → L)
    (h : ∀ x, predict (fun i => enc i (x i)) = law x)
    (i : I) (u v : S i) (huv : enc i u = enc i v) :
    ContextEq (LawEq law) i u v := by
  intro b
  change law (Function.update b i u) = law (Function.update b i v)
  rw [← h (Function.update b i u), ← h (Function.update b i v)]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simpa using huv
  · simp [Function.update_of_ne hj]

/-- Finite alphabet lower bound for any surjective local encoder. -/
theorem card_context_le {I : Type} [DecidableEq I]
    {S Z : I → Type} {L : Type} (law : Plant S → L)
    (enc : (i : I) → S i → Z i) (predict : Plant Z → L)
    (h : ∀ x, predict (fun i => enc i (x i)) = law x)
    (hsurj : ∀ i, Function.Surjective (enc i)) (i : I)
    [Fintype (Z i)] [Fintype (Class (LawEq law) (law_equivalence law) i)] :
    Fintype.card (Class (LawEq law) (law_equivalence law) i) ≤
      Fintype.card (Z i) := by
  classical
  let r : Z i → S i := fun z => Classical.choose (hsurj i z)
  have hr : ∀ z, enc i (r z) = z := fun z => Classical.choose_spec (hsurj i z)
  let f : Z i → Class (LawEq law) (law_equivalence law) i :=
    fun z => Quotient.mk _ (r z)
  apply Fintype.card_le_of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine ⟨enc i x, ?_⟩
    apply Quotient.sound
    exact local_fiber_refines law enc predict h i (r (enc i x)) x (hr _)

/-- A deterministic representative realization. The maps enc and rep are
explicit: no equality of encoded microscopic next states is assumed. -/
def weakStep {I A : Type} {S Z : I → Type}
    (step : A → Plant S → Plant S)
    (enc : (i : I) → S i → Z i) (rep : (i : I) → Z i → S i)
    (a : A) (z : Plant Z) : Plant Z :=
  fun i => enc i (step a (fun j => rep j (z j)) i)

def weakOut {I O : Type} {S Z : I → Type}
    (out : Plant S → O) (rep : (i : I) → Z i → S i)
    (z : Plant Z) : O :=
  out (fun j => rep j (z j))

theorem weak_trace {I A O : Type} {S Z : I → Type}
    (step : A → Plant S → Plant S) (out : Plant S → O)
    (enc : (i : I) → S i → Z i) (rep : (i : I) → Z i → S i)
    (hrep : ∀ x : Plant S, TraceEq step out x
      (fun j => rep j (enc j (x j)))) :
    ∀ (w : List A) (x : Plant S),
      weakOut out rep (run (weakStep step enc rep) w (fun j => enc j (x j))) =
      out (run step w x) := by
  intro w
  induction w with
  | nil =>
    intro x
    exact (hrep x []).symm
  | cons a w ih =>
    intro x
    change weakOut out rep
      (run (weakStep step enc rep) w
        (fun j => enc j (step a (fun k => rep k (enc k (x k))) j))) =
      out (run step (a :: w) x)
    rw [ih]
    exact (hrep x (a :: w)).symm

/-- Actual simultaneous quotient realization: a representative tuple exists
and contextual equivalence implies the required trace identity. -/
theorem contextual_realization {I A O : Type} [Fintype I] [DecidableEq I]
    {S : I → Type} (step : A → Plant S → Plant S) (out : Plant S → O) :
    let E := TraceEq step out
    let hE := trace_equivalence step out
    ∃ rep : (i : I) → Class E hE i → S i,
      (∀ i z, Quotient.mk (contextSetoid E hE i) (rep i z) = z) ∧
      (∀ w x, weakOut out rep
        (run (weakStep step (fun i => Quotient.mk (contextSetoid E hE i)) rep)
          w (classMap E hE x)) = out (run step w x)) := by
  classical
  dsimp only
  let E := TraceEq step out
  let hE := trace_equivalence step out
  have h : ∀ i (z : Class E hE i),
      ∃ x : S i, Quotient.mk (contextSetoid E hE i) x = z := by
    intro i z
    induction z using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  choose rep hrep using h
  refine ⟨rep, hrep, ?_⟩
  apply weak_trace
  intro x
  apply context_product I S E hE
  intro i
  exact Quotient.exact (hrep i (Quotient.mk (contextSetoid E hE i) (x i))).symm

/-- Graph and local-action dependence of the weak update: equality of all
declared incoming labels implies equality of their representative inputs. -/
theorem weak_graph {I : Type} {U S Z : I → Type}
    (N : I → I → Prop) (step : Plant U → Plant S → Plant S)
    (enc : (i : I) → S i → Z i) (rep : (i : I) → Z i → S i)
    (hstep : ∀ i a a' x y, a i = a' i →
      (∀ j, N i j → x j = y j) → step a x i = step a' y i)
    (i : I) (a a' : Plant U) (z z' : Plant Z)
    (ha : a i = a' i) (hz : ∀ j, N i j → z j = z' j) :
    weakStep step enc rep a z i = weakStep step enc rep a' z' i := by
  apply congrArg (enc i)
  apply hstep i a a' _ _ ha
  intro j hj
  exact congrArg (rep j) (hz j hj)

end Nightfall.GSP
