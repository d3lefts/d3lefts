import ExtendedStatements
import GSPStaticCode

namespace BranchMagic

open Nightfall.GSP.StaticCode Nightfall.GSP.Information

/-- Proposition 17.2, common-information clause. Source theorem recovered
from GSP static-code replay 47734920027, not a new proof. The GSP
product-generator infimum is measured in nats, hence division by log 2. -/
def codeWynerDimension : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I]
    (C : Submodule (ZMod 2) (I → ZMod 2)) [Fintype C],
    MinimumDistance C 2 →
    wyner (X := fun _ : I => ZMod 2) (codeMass C) / Real.log 2 =
      Module.finrank (ZMod 2) C

def binaryParity (x : ℕ) : ℕ :=
  ((List.range 7).filter (fun j => x.testBit j)).length % 2

def tOdd : List ℕ := [3,17,27,31,32,39,49,85,88]
def tEven : List ℕ := [119,122]

def tExponent (x : ℕ) : ℤ :=
  (tOdd.map (fun y => (binaryParity (y &&& x) : ℤ))).sum +
  2 * (tEven.map (fun y => (binaryParity (y &&& x) : ℤ))).sum

/-- Theorem 13.4 upper-bound witness in the actual mod-eight phase
polynomial model. No lower bound or circuit compilation claimed here. -/
def seedTWitness : Prop :=
  tOdd.length = 9 ∧ tOdd.Nodup ∧
  (∀ x : Fin 128, ∀ i : Fin 7,
    let g := (seedPairs i).1
    let v := (seedPairs i).2
    (tExponent x.val - tExponent (Nat.xor x.val g) -
      tExponent (Nat.xor x.val v) + tExponent (Nat.xor (Nat.xor x.val g) v)) % 8 = 4)

def steaneMasks : List ℕ := [0,85,102,51,120,45,30,75]
def steaneLogical : List ℕ := steaneMasks.map (fun u => Nat.xor u 127)
def steaneAuthorized (S : ℕ) : Bool :=
  steaneLogical.any (fun u => (u &&& S) == u)

def projectedMask (S : ℕ) (b : Bool) (u : ℕ) : ℕ :=
  (Nat.xor u (if b then 127 else 0)) &&& S

/-- Exact finite classical access certificate for Lemma 18.1:
authorized sets have disjoint projections; for unauthorized sets every
mask has a matching projected mask from the opposite bit. The latter
is strengthened to multiplicity equality by the separate count check. -/
def steaneAccess : Prop :=
  (∀ S : Fin 128, steaneAuthorized S.val = true ↔
    ∀ u ∈ steaneMasks, ∀ v ∈ steaneMasks,
      projectedMask S.val false u ≠ projectedMask S.val true v) ∧
  ((List.range 128).filter steaneAuthorized).length = 64 ∧
  (∀ S : Fin 128, steaneAuthorized S.val = true → 3 ≤
    ((List.range 7).filter (fun j => S.val.testBit j)).length) ∧
  steaneAuthorized 7 = true

def steaneEqualCounts : Prop :=
  ∀ S : Fin 128, steaneAuthorized S.val = false →
    ∀ u : Fin 128,
      (steaneMasks.map (projectedMask S.val false)).count u.val =
      (steaneMasks.map (projectedMask S.val true)).count u.val

end BranchMagic
