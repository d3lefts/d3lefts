import GSPQuantumRACTree
import QICLean.Channel.KrausMap.KrausCPTP

namespace Nightfall.GSP.QuantumPredictive
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
noncomputable section

variable {A O H : Type} [Fintype H] [DecidableEq H]

abbrev Operator (H : Type) := Matrix H H ℂ
abbrev Instrument (A O H : Type) := A × O → Operator H →ₗ[ℂ] Operator H

/-- The unnormalized state after a specified action/outcome word,
using actual linear quantum-operation maps. Its trace is the word law. -/
def evolve (K : Instrument A O H) : List (A×O) → Operator H → Operator H
  | [],ρ=>ρ
  | a::w,ρ=>evolve K w (K a ρ)

def wordTrace (K : Instrument A O H) (w : List (A×O)) (ρ : Operator H) : ℂ :=
  (evolve K w ρ).trace

/-- Heisenberg pullback of the terminal identity through each specified
instrument outcome, in the reverse order of Schrödinger evolution. -/
def effect (K : Instrument A O H) : List (A×O) → Operator H
  | []=>1
  | a::w=>Matrix.traceAdjointMap (K a) (effect K w)

theorem actual_word_expectation (K : Instrument A O H) :
    ∀ w ρ,wordTrace K w ρ=(ρ*effect K w).trace := by
  intro w
  induction w with
  | nil => intro ρ; simp [wordTrace,evolve,effect]
  | cons a w ih =>
    intro ρ
    change wordTrace K w (K a ρ)=(ρ*Matrix.traceAdjointMap (K a) (effect K w)).trace
    rw [ih,Matrix.trace_mul_comm ρ,Matrix.trace_traceAdjointMap_mul,Matrix.trace_mul_comm]

def predictiveOperatorSpan (K : Instrument A O H) : Submodule ℂ (Operator H) :=
  Submodule.span ℂ (Set.range (effect K))

def expectationDifference (ρ σ : Operator H) : Operator H →ₗ[ℂ] ℂ where
  toFun E := (ρ*E).trace-(σ*E).trace
  map_add' := by
    intro E F
    simp only [Matrix.mul_add,Matrix.trace_add]
    ring
  map_smul' := by
    intro a E
    simp [Matrix.mul_smul,Matrix.trace_smul,smul_sub] <;> ring

/-- Actual word-law equality is equivalent to equality of expectations
on the full Heisenberg span. The result holds for every instrument
with CP outcome maps and, more generally, for all linear maps.
It asserts no physical factorization or completely positive quotient. -/
theorem quantum_predictive_span_iff (K : Instrument A O H) (ρ σ : Operator H) :
    (∀ w,wordTrace K w ρ=wordTrace K w σ) ↔
    ∀ E∈predictiveOperatorSpan K,(ρ*E).trace=(σ*E).trace := by
  constructor
  · intro h
    have hle : predictiveOperatorSpan K≤LinearMap.ker (expectationDifference ρ σ) := by
      apply Submodule.span_le.mpr
      rintro E ⟨w,rfl⟩
      change (ρ*effect K w).trace-(σ*effect K w).trace=0
      rw [←actual_word_expectation,←actual_word_expectation,h,sub_self]
    intro E hE
    exact sub_eq_zero.mp (hle hE)
  · intro h w
    rw [actual_word_expectation,actual_word_expectation]
    exact h _ (Submodule.subset_span ⟨w,rfl⟩)

theorem effects_positive (K : Instrument A O H) (hK : ∀ a,IsKrausCP (K a)) :
    ∀ w,(effect K w).PosSemidef := by
  intro w
  induction w with
  | nil => exact Matrix.PosSemidef.one
  | cons a w ih =>
    exact (hK a).traceAdjointMap.map_posSemidef ih

end
end Nightfall.GSP.QuantumPredictive
