import Models
import TensorZeroCircuitDecomposition
import TensorSymmetricDifferenceXor
import Mathlib.Data.Nat.Choose.Basic

namespace Nightfall.TensorCharacterV12.FiberCount
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.StructuralInformation.TensorZeroCircuitDecomposition
open Nightfall.StructuralInformation.TensorSymmetricDifferenceXor
set_option maxHeartbeats 15000000
noncomputable def varying {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (E : Finset I) : Finset J := by
  classical
  exact univ.filter (fun j => ∃ a ∈ E, ∃ b ∈ E, f a j ≠ f b j)

noncomputable def sites {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) : List (Finset I) → Finset J
  | [] => ∅
  | E :: rest => varying f E ∪ sites f rest

noncomputable def matchRows {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (b : I) (S : Finset J) : Finset I := by
  classical
  exact univ.filter (fun a => ∀ j ∉ S, f a j = f b j)

noncomputable def eligible {I J A : Type*} [Fintype I] [DecidableEq I]
    (f : I → J → A) (B : Finset I) (S : Finset J) : Finset I :=
  B.biUnion (fun b => matchRows f b S)

noncomputable def shortSupports {I : Type*} [DecidableEq I]
    (R : Finset I) (d : ℕ) : Finset (Finset I) :=
  (Icc 1 d).biUnion (fun k => R.powersetCard k)

noncomputable def primitiveFiber {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (g : I → G) (d : ℕ) (z : G) : Finset (Finset I) := by
  classical
  exact univ.filter (fun U => Primitive g U ∧ U.card ≤ d ∧ (∑ i ∈ U, g i) = z)

def Kbound (L Q d : ℕ) : ℕ :=
  max 1 (∑ j ∈ range (min L (2*d-2)+1),
    L.choose j * ∑ u ∈ Icc 1 d, (d*Q^j).choose u)

theorem mem_blocksUnion_iff {I : Type*} [DecidableEq I]
    (parts : List (Finset I)) (a : I) :
    a ∈ blocksUnion parts ↔ ∃ E ∈ parts, a ∈ E := by sorry

theorem varying_subset_sites {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (parts : List (Finset I)) (E : Finset I) (hE : E ∈ parts) :
    varying f E ⊆ sites f parts := by sorry

theorem sites_budget {I J A : Type*} [Fintype J] [DecidableEq J]
    (f : I → J → A) (parts : List (Finset I))
    (h : ∀ E ∈ parts, (varying f E).card+2 ≤ E.card) :
    (sites f parts).card+2*parts.length ≤ (parts.map Finset.card).sum := by sorry

theorem primitive_pair_cover {I J A G : Type*} [DecidableEq I]
    [Fintype J] [DecidableEq J] [AddCommGroup G]
    (f : I → J → A) (g : I → G) (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E →
      (varying f E).card+2 ≤ E.card)
    (U B : Finset I) (d : ℕ) (hU : U.card ≤ d) (hB : B.card ≤ d)
    (hp : Primitive g U) (hq : Primitive g B)
    (heq : (∑ i ∈ U,g i) = ∑ i ∈ B,g i) :
    ∃ S : Finset J, S.card ≤ 2*d-2 ∧
      ∀ a ∈ U, ∃ b ∈ B, ∀ j ∉ S, f a j = f b j := by sorry

theorem matchRows_card {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : I → J → A) (hf : Function.Injective f) (b : I)
    (S : Finset J) :
    (matchRows f b S).card ≤ (Fintype.card A)^S.card := by sorry

theorem eligible_card {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (f : I → J → A) (hf : Function.Injective f)
    (B : Finset I) (S : Finset J) (d : ℕ) (hB : B.card ≤ d) :
    (eligible f B S).card ≤ d*(Fintype.card A)^S.card := by sorry

theorem shortSupports_card {I : Type*} [DecidableEq I]
    (R : Finset I) (d n : ℕ) (hR : R.card ≤ n) :
    (shortSupports R d).card ≤ ∑ u ∈ Icc 1 d, n.choose u := by sorry

theorem primitive_fiber_bound {I J A G : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype A] [AddCommGroup G]
    (f : I → J → A) (hf : Function.Injective f) (g : I → G)
    (h₂ : ∀ x : G,x+x=0)
    (hlocal : ∀ E : Finset I, IsMinimalZeroCircuit g E →
      (varying f E).card+2 ≤ E.card) (d : ℕ) (z : G) :
    (primitiveFiber g d z).card ≤ Kbound (Fintype.card J) (Fintype.card A) d := by sorry

end Nightfall.TensorCharacterV12.FiberCount
