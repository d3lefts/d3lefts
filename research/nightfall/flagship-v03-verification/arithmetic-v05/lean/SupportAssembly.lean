import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

open scoped BigOperators
namespace Nightfall.FiniteClassification

/-- Freeze a coordinate support, interpreting its free values as units and
all omitted coordinates as exact zeros. -/
def assembleSupport {I K : Type*} [DecidableEq I] [MonoidWithZero K]
    (S : Finset I) (u : S → Kˣ) (i : I) : K :=
  if h : i ∈ S then (u ⟨i,h⟩ : K) else 0

theorem assembleSupport_ne_zero_iff {I K : Type*} [DecidableEq I] [GroupWithZero K]
    (S : Finset I) (u : S → Kˣ) (i : I) :
    assembleSupport S u i ≠ 0 ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · simp [assembleSupport, hi]
  · simp [assembleSupport, hi]

/-- The original monomial vanishes if any omitted coordinate has
positive exponent; otherwise it is exactly its restricted torus monomial. -/
theorem monomial_on_assembled_support {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (S : Finset I) (u : S → Kˣ) (α : I → ℕ) :
    (∏ i : I, assembleSupport S u i ^ α i) =
      if (∀ i, i ∉ S → α i = 0) then (∏ i : S, (u i : K) ^ α i.val) else 0 := by
  classical
  by_cases h : ∀ i, i ∉ S → α i = 0
  · rw [ite_eq_left h]
    have he : (∏ i : I, assembleSupport S u i ^ α i) =
        ∏ i ∈ S, assembleSupport S u i ^ α i := by
      symm
      apply Finset.prod_subset (Finset.subset_univ S)
      intro i _ hi
      rw [h i hi,pow_zero]
    rw [he,Finset.univ_eq_attach]
    rw [← Finset.prod_attach S (fun i : I => assembleSupport S u i ^ α i)]
    apply Finset.prod_congr rfl
    intro i _
    simp [assembleSupport,i.property]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,ha⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [assembleSupport,hi,zero_pow ha]

#print axioms monomial_on_assembled_support
end Nightfall.FiniteClassification
