import CorrectedStatements

namespace BranchMagic

def ReadPolicy (X : Type) := ℕ → List ℝ → X → ℝ

/-- Newest-first transcript, with readout selection at time t depending on the prior replies. -/
def transcript {X : Type} (read : ReadPolicy X) : ℕ → X → List ℝ
  | 0, _ => []
  | n + 1, x => let h := transcript read n x; read n h x :: h

def tailPolicy {X : Type} (read : ReadPolicy X) (y : ℝ) : ReadPolicy X :=
  fun t h x => read (t + 1) (h ++ [y]) x

/-- Correct fibre restriction: the length of this protocol, not the minimum
over unrelated protocols, bounds the cost of its first-reading fibres. -/
def fibreRestriction : Prop :=
  ∀ (X : Type) (read : ReadPolicy X) (n : ℕ) (y : ℝ),
    Function.Injective (transcript read (n + 1)) →
    Function.Injective
      (fun x : {x : X // read 0 [] x = y} => transcript (tailPolicy read y) n x.val)

def directRead : ReadPolicy Bool := fun _ _ x => if x then 1 else 0
def paddedRead : ReadPolicy Bool := fun t _ x => if t = 0 then 0 else if x then 1 else 0

/-- The compact discrete two-point space has minimum exact length one,
but its exact length-two padded protocol has a constant first readout. -/
def lemma33Counterexample : Prop :=
  Function.Injective (transcript directRead 1) ∧
  (∀ read : ReadPolicy Bool, ¬ Function.Injective (transcript read 0)) ∧
  Function.Injective (transcript paddedRead 2) ∧
  (∀ x : Bool, paddedRead 0 [] x = 0)

/-- Proposition 5.9: evaluating the whole repertoire separates points.
The continuous injection into R^p is an explicit map, not an assumed embedding. -/
def repertoireBound : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (p n : ℕ)
    (menu : Fin p → X → ℝ) (choose : ℕ → List ℝ → Fin p),
    (∀ i, Continuous (menu i)) →
    Function.Injective (transcript (fun t h x => menu (choose t h) x) n) →
    ∃ F : X → (Fin p → ℝ), Continuous F ∧ Function.Injective F

def bitInt (a : ZMod 2) : ℤ := if a = 0 then 0 else 1

/-- Lemma 11.4, for arbitrary additive binary characters. -/
def parityDifference : Prop :=
  ∀ (V : Type) [AddMonoid V] (y : V →+ ZMod 2) (x g v : V),
    bitInt (y x) - bitInt (y (x + g)) - bitInt (y (x + v)) +
      bitInt (y (x + g + v)) =
      bitInt (y g) * bitInt (y v) * (4 * bitInt (y x) - 2)

def seedPairs : Fin 7 → ℕ × ℕ :=
  ![(65, 1), (68, 3), (72, 32), (81, 60), (93, 27), (98, 46), (126, 43)]

/-- Explicit phase polynomial in Theorem 13.1, with zero-based bit indexing. -/
def seedPhase (x : ℕ) : Bool :=
  let a := x.testBit 0
  let b := x.testBit 1
  let c := x.testBit 2
  let d := x.testBit 3
  let e := x.testBit 4
  let f := x.testBit 5
  let g := x.testBit 6
  Bool.xor
    (Bool.xor (b && f && Bool.xor d g) (b && Bool.xor a d && Bool.xor a e))
    (Bool.xor (c && f && Bool.xor (Bool.xor a e) f)
      (Bool.xor (a && g) (Bool.xor (c && f) (f && g))))

/-- The 896 exact four-point cubic phase identities in Theorem 13.1.
This endpoint does not prove the code visibility or UDA claims. -/
def seedCubicWitness : Prop :=
  ∀ x : Fin 128, ∀ i : Fin 7,
    let g := (seedPairs i).1
    let v := (seedPairs i).2
    Bool.xor (Bool.xor (seedPhase x.val) (seedPhase (Nat.xor x.val g)))
      (Bool.xor (seedPhase (Nat.xor x.val v)) (seedPhase (Nat.xor (Nat.xor x.val g) v))) = true

end BranchMagic
