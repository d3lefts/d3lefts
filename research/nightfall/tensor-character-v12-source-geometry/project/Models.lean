import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
abbrev F2 := ZMod 2

def tens {I P K : Type*} (p : I → P → F2) (b : I → K → F2) :
    I → P × K → F2 :=
  fun i x => p i x.1 * b i x.2

noncomputable def rowRank {I P : Type*} (p : I → P → F2) : ℕ :=
  Module.finrank F2 (Submodule.span F2 (Set.range p))

def Splits {I P : Type*} [Fintype I] (p : I → P → F2) (A : Finset I) : Prop :=
  ∀ c : I → F2, (∀ x, ∑ i, c i*p i x = 0) →
    ∀ x, ∑ i ∈ A, c i*p i x = 0

def Connected {I P : Type*} [Fintype I] (p : I → P → F2) : Prop :=
  ∀ A : Finset I, A.Nonempty → A ≠ univ → ¬ Splits p A

universe u

def Coord (K : Type u) : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => Coord K n × K

instance coordFintype (K : Type*) [Fintype K] (n : ℕ) : Fintype (Coord K n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (Coord K n × K)
    infer_instance

def prefixTensor {I K : Type*} (f : I → ℕ → K → F2) :
    (n : ℕ) → I → Coord K n → F2
  | 0 => fun _ _ => 1
  | n+1 => tens (prefixTensor f n) (fun i => f i n)

def Varying {I K : Type*} (f : I → ℕ → K → F2) (j : ℕ) : Prop :=
  ∃ i i', f i j ≠ f i' j

noncomputable instance varyingDecidable {I K : Type*} (f : I → ℕ → K → F2) : DecidablePred (Varying f) := Classical.decPred _

end Nightfall.TensorCharacterV12.Wave4

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
noncomputable def rowSpan {I P : Type*} (p : I → P → F2) (A : Finset I) :
    Submodule F2 (P → F2) := Submodule.span F2 (p '' (A : Set I))
end Nightfall.TensorCharacterV12.Wave4
