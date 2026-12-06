import GSPInitializationLift
import GSPNoisy
import GSPRelabel

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6
open Nightfall.GSP.Information

/-- Frozen source Proposition 3.5: arbitrarily many distinct predictive
laws, exact stochastic three-state realization, and its minimality. -/
def RandomInitialization35 : Prop :=
  ∀ m : ℕ,
    let P := Fin (m+3)
    let p0 : P := ⟨0, by omega⟩
    let p1 : P := ⟨m+2, by omega⟩
    let prob := RandomInitialization.parameters m
    let K := RandomInitialization.originalKernel p0 prob
    let out := RandomInitialization.originalOut (P := P)
    let R := RandomInitialization.reducedKernel
    let rout := RandomInitialization.reducedOut
    let init := RandomInitialization.init prob
    m ≤ Fintype.card (RandomInitialization.Original P) ∧
    Function.Injective (fun x : RandomInitialization.Original P => fun w final =>
      wordLaw K out w final x) ∧
    (∀ x y, 0 ≤ K () x y) ∧ (∀ x, ∑ y, K () x y = 1) ∧
    (∀ x y, 0 ≤ R () x y) ∧ (∀ x, ∑ y, R () x y = 1) ∧
    (∀ x z, 0 ≤ init x z) ∧ (∀ x, ∑ z, init x z = 1) ∧
    (∀ x w final, wordLaw K out w final x =
      ∑ z, init x z * wordLaw R rout w final z) ∧
    (∀ (Z : Type) [Fintype Z] [DecidableEq Z]
      (o : Z → Bool) (L : Unit → Z → Z → ℝ)
      (w : RandomInitialization.Original P → Z → ℝ),
      (∀ x z, 0 ≤ w x z) → (∀ x, ∑ z, w x z = 1) →
      (∀ x word final, wordLaw K out word final x =
        ∑ z, w x z * wordLaw L o word final z) →
      3 ≤ Fintype.card Z)

/-- Frozen source Proposition 6.3: actual independent bit noise,
uniform-in-state total variation, decoded exact center record, and the
joint alphabet lower bound. The replacement law is unrestricted in
its dependence on the entire encoded state. -/
def NoisyClosure63 : Prop :=
  ∀ (k n : ℕ) (Z : Noisy.Node (Fin k) → Type)
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (e : (i : Noisy.Node (Fin k)) → (Fin n → Noisy.F) → Z i)
    (d : Z Noisy.Node.c → (Fin n → Noisy.F))
    (η ε : ℝ) (Q : Plant Z → Plant Z → ℝ),
    (∀ x, d (e .c x) = x) → 0 ≤ η → η < 1/2 →
    ε < (1-2*η)/2 → (∀ z z', 0 ≤ Q z z') →
    Noisy.ApproximateClosure e η ε Q →
    (∀ i, Function.Injective (e i)) ∧
    (∀ i, 2^n ≤ Fintype.card (Z i)) ∧
    2^((k+3)*n) ≤ Fintype.card (Plant Z)

/-- Identity encoding attains the noisy closure bound with a normalized
nonnegative kernel, not only an event-level surrogate. -/
def NoisyClosureAttainment63 : Prop :=
  ∀ (k n : ℕ) (η ε : ℝ), 0 ≤ η → η < 1/2 → 0 ≤ ε →
    ∃ Q : Plant (fun _ : Noisy.Node (Fin k) => Fin n → Noisy.F) →
        Plant (fun _ : Noisy.Node (Fin k) => Fin n → Noisy.F) → ℝ,
      (∀ z z', 0 ≤ Q z z') ∧
      Noisy.ApproximateClosure (fun _ x => x) η ε Q ∧
      Fintype.card (Plant (fun _ : Noisy.Node (Fin k) => Fin n → Noisy.F)) =
        2^((k+3)*n)

/-- Frozen source Theorem 7.2, information clauses, stated on the actual
surjective contextual-label maps and arbitrary independent input laws.
The equality criterion is the equivalent one-coordinate form in print. -/
def Rectangle72 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X Z : I → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    (Y : Type) [Fintype Y] [DecidableEq Y]
    (z : (i : I) → X i → Z i) (f : Plant Z → Y)
    (p : (i : I) → X i → ℝ),
    (∀ i, Function.Surjective (z i)) →
    (∀ i x, 0 ≤ p i x) → (∀ i, ∑ x, p i x = 1) →
    let q := sliceMass (Relabel.labels z) (prodMass p)
    let hy := sliceMass f q
    let Hcond := ∑ y, hy y * entropy (conditionalMass f q y)
    conditionalWyner (f ∘ Relabel.labels z) (prodMass p) = conditionalWyner f q ∧
    conditionalWyner f q ≤ Hcond ∧
    Hcond = (∑ i, entropy (sliceMass (z i) (p i))) - entropy hy ∧
    (conditionalWyner f q = Hcond ↔
      ∀ x y : Plant Z, 0 < q x → 0 < q y → f x = f y →
        (∃ i, ∀ j, j ≠ i → x j = y j) → x = y)

end Nightfall.GSP.Manuscript
