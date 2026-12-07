import GSPAffineInformation
import GSPDigitalRealization
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Nightfall.GSP.RevisedCoding
open Nightfall.GEv6 Nightfall.GSP.Information
open InformationTheory
open scoped BigOperators
noncomputable section

def PositiveSupport {V : Type} (p : V → ℝ) := {v : V // 0 < p v}

instance supportFinite {V : Type} [Finite V] (p : V → ℝ) :
    Finite (PositiveSupport p) := by
  unfold PositiveSupport
  infer_instance

noncomputable instance supportFintype {V : Type} [Fintype V] (p : V → ℝ) :
    Fintype (PositiveSupport p) := Fintype.ofFinite _

def onSupport {V : Type} (p : V → ℝ) (x : PositiveSupport p) : ℝ := p x.1

def PrefixCode {V : Type} (w : V → List (Fin 2)) : Prop :=
  Function.Injective w ∧ IsPrefixFree (Set.range w)

def expectedLength {V : Type} [Fintype V] (p : V → ℝ) (w : V → List (Fin 2)) : ℝ :=
  ∑ v, p v * (w v).length

def entropyBits {V : Type} [Fintype V] (p : V → ℝ) : ℝ :=
  Nightfall.GEv6.entropy p / Real.log 2

def blockMass {V : Type} [Fintype V] (p : V → ℝ) (m : ℕ) : (Fin m → V) → ℝ :=
  prodMass (fun _ : Fin m => p)

def costSet {V : Type} [Fintype V] (p : V → ℝ) : Set ℝ :=
  {r | ∃ w : PositiveSupport p → List (Fin 2), PrefixCode w ∧
    expectedLength (onSupport p) w = r}

def optimalLength {V : Type} [Fintype V] (p : V → ℝ) : ℝ := sInf (costSet p)

-- All three claims use actual injective prefix-free word maps, not arbitrary lengths.
def Frozen_kraft_sufficiency : Prop :=
  ∀ (V : Type) [Fintype V] (l : V → ℕ),
    (∑ v, (1 / 2 : ℝ) ^ l v) ≤ 1 →
    ∃ w : V → List (Fin 2), PrefixCode w ∧ ∀ v, (w v).length = l v

def Frozen_prefix_source_bound : Prop :=
  ∀ (V : Type) [Fintype V] (p : V → ℝ),
    (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
    (∀ w : PositiveSupport p → List (Fin 2), PrefixCode w →
      entropyBits p ≤ expectedLength (onSupport p) w) ∧
    (∃ w : PositiveSupport p → List (Fin 2), PrefixCode w ∧
      expectedLength (onSupport p) w < entropyBits p + 1)

def Frozen_prefix_minimum : Prop :=
  ∀ (V : Type) [Fintype V] (p : V → ℝ),
    (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
    IsLeast (costSet p) (optimalLength p) ∧
    entropyBits p ≤ optimalLength p ∧ optimalLength p < entropyBits p + 1

def Frozen_iid_prefix_rate : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : V → ℝ),
    (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
    (∀ m : ℕ, (m : ℝ) * entropyBits p ≤ optimalLength (blockMass p m) ∧
      optimalLength (blockMass p m) < (m : ℝ) * entropyBits p + 1) ∧
    Filter.Tendsto (fun m : ℕ => optimalLength (blockMass p m) / (m : ℝ))
      Filter.atTop (nhds (entropyBits p))

def Frozen_binary_field_width : Prop :=
  ∀ (S : Type) [Fintype S] (q r b : ℕ), 1 < q → Fintype.card S = q ^ r →
    ((∃ e : S → Fin b → Bool, Function.Injective e) ↔
      ⌈(r : ℝ) * Real.logb 2 (q : ℝ)⌉₊ ≤ b)

end
end Nightfall.GSP.RevisedCoding
