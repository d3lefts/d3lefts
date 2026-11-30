import LogModels

namespace Nightfall.TensorCharacterV21.RealSeries
open Finset
set_option maxHeartbeats 10000000
theorem squareIndex_apply {I : Type*} [DecidableEq I] (S : Finset I) (i : I) :
    squareIndex S i = if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [squareIndex]
  | @insert a S ha ih =>
    have hh : squareIndex (insert a S) = Finsupp.single a 1 + squareIndex S := by
      simp [squareIndex,Finset.sum_insert ha]
    rw [hh,Finsupp.add_apply,ih]
    by_cases h : a = i
    · subst a; simp [ha]
    · simp [Finsupp.single_apply,h,Ne.symm h]

theorem squareIndex_injective {I : Type*} [DecidableEq I] :
    Function.Injective (squareIndex (I := I)) := by
  intro S T h
  ext i
  have he := congrArg (fun m : I →₀ ℕ => m i) h
  rw [squareIndex_apply,squareIndex_apply] at he
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

theorem squareIndex_union {I : Type*} [DecidableEq I] (S T : Finset I)
    (hd : Disjoint S T) :
    squareIndex (S ∪ T) = squareIndex S + squareIndex T := by
  classical
  unfold squareIndex
  exact Finset.sum_union hd

theorem squareIndex_sdiff {I : Type*} [DecidableEq I] (S U : Finset I)
    (h : U ⊆ S) :
    squareIndex U + squareIndex (S \ U) = squareIndex S := by
  classical
  have hd : Disjoint U (S \ U) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  rw [← squareIndex_union U (S \ U) hd]
  apply congrArg squareIndex
  ext i
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact h hi
    · exact (Finset.mem_sdiff.mp hi).1
  · intro hi
    by_cases hu : i ∈ U
    · exact Finset.mem_union.mpr (Or.inl hu)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi,hu⟩))

theorem squareIndex_decompose {I : Type*} [DecidableEq I] (S : Finset I)
    (m n : I →₀ ℕ) (h : m+n = squareIndex S) :
    m.support ⊆ S ∧ m = squareIndex m.support ∧
      n = squareIndex (S \ m.support) := by
  classical
  have hpoint (i : I) : m i+n i = if i ∈ S then 1 else 0 := by
    have hh := congrArg (fun z : I →₀ ℕ => z i) h
    simpa only [Finsupp.add_apply,squareIndex_apply] using hh
  have hs : m.support ⊆ S := by
    intro i hi
    have hne := Finsupp.mem_support_iff.mp hi
    by_contra hn
    have hh := hpoint i
    simp [hn] at hh
    omega
  refine ⟨hs,?_,?_⟩
  · ext i
    rw [squareIndex_apply]
    have hh := hpoint i
    by_cases hi : i ∈ m.support
    · have hm := Finsupp.mem_support_iff.mp hi
      simp [hi,hs hi] at hh ⊢
      omega
    · have hm : m i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      simp [hi,hm]
  · ext i
    rw [squareIndex_apply]
    have hh := hpoint i
    by_cases hi : i ∈ m.support
    · have hm := Finsupp.mem_support_iff.mp hi
      have hnot : i ∉ S \ m.support := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [hs hi,hnot] at hh ⊢
      omega
    · have hm : m i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      by_cases hS : i ∈ S <;> simp [hm,hi,hS] at hh ⊢ <;> omega

theorem coeff_mul_squarefree {I : Type*} [DecidableEq I]
    (P Q : MvPolynomial I ℝ) (S : Finset I) :
    (P*Q).coeff (squareIndex S) =
      ∑ U ∈ S.powerset, P.coeff (squareIndex U) * Q.coeff (squareIndex (S \ U)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  symm
  refine Finset.sum_bij (fun U _ => (squareIndex U,squareIndex (S \ U))) ?_ ?_ ?_ ?_
  · intro U hU
    exact Finset.mem_antidiagonal.mpr (squareIndex_sdiff S U (Finset.mem_powerset.mp hU))
  · intro U _ V _ he
    exact squareIndex_injective (congrArg Prod.fst he)
  · intro z hz
    obtain ⟨hS,hm,hn⟩ := squareIndex_decompose S z.1 z.2 (Finset.mem_antidiagonal.mp hz)
    exact ⟨z.1.support,Finset.mem_powerset.mpr hS,Prod.ext hm.symm hn.symm⟩
  · intro U _
    rfl

end Nightfall.TensorCharacterV21.RealSeries
