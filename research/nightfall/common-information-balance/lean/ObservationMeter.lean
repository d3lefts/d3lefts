import ObservationOperational

namespace Nightfall.ObservationCapacity.Operational

open scoped BigOperators
open Nightfall.ObservationCapacity

section Local

variable {X L : Type*} [Fintype X] [DecidableEq X]

/-- A physical permutation matrix, acting on basis columns. -/
def permMatrix (e : X ≃ X) : Mat X X :=
  fun y x => if y = e x then 1 else 0

theorem perm_columns (e : X ≃ X) (x x' : X) :
    (∑ y, star (permMatrix e y x) * permMatrix e y x') =
      if x = x' then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (e x)]
  · by_cases h : x = x'
    · subst x'
      simp [permMatrix]
    · have he : e x ≠ e x' := fun h' => h (e.injective h')
      simp [permMatrix, h, he]
  · intro y _ hy
    simp [permMatrix, hy]
  · simp

theorem perm_complete (e : X ≃ X) :
    CompleteKraus 1 (fun _ => permMatrix e) := by
  intro x x'
  simpa using perm_columns e x x'

/-- Coarse projectors measure only the specified label, not basis vectors. -/
def readoutProjector [DecidableEq L] (label : X → L) (l : L) : Mat X X :=
  fun y x => if y = x ∧ label x = l then 1 else 0

theorem projector_columns [DecidableEq L] (label : X → L) (l : L)
    (x x' : X) :
    (∑ y, star (readoutProjector label l y x) * readoutProjector label l y x') =
      if x = x' ∧ label x = l then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single x]
  · by_cases h : x = x'
    · subst x'
      by_cases h' : label x = l <;> simp [readoutProjector, h']
    · simp [readoutProjector, h]
  · intro y _ hy
    simp [readoutProjector, hy]
  · simp

theorem projectors_complete [Fintype L] [DecidableEq L] (label : X → L)
    (e : Fin (Fintype.card L) ≃ L) :
    CompleteKraus (Fintype.card L) (fun i => readoutProjector label (e i)) := by
  classical
  intro x x'
  simp_rw [projector_columns]
  by_cases h : x = x'
  · subst x'
    rw [Finset.sum_eq_single (e.symm (label x))]
    · simp
    · intro j _ hj
      have hne : label x ≠ e j := by
        intro he
        apply hj
        apply e.injective
        simpa using he.symm
      simp [hne]
    · simp
  · simp [h]

end Local

section MeterPhysics

variable {J X : Type*} [AddCommGroup J] [Fintype J] [DecidableEq J]

def translation (s : J) : J ≃ J where
  toFun k := k + s
  invFun u := u - s
  left_inv k := by abel
  right_inv u := by abel

def controlledShift (s : X → J) : X × J ≃ X × J where
  toFun x := (x.1, x.2 + s x.1)
  invFun x := (x.1, x.2 - s x.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 + s x.1 - s x.1 = x.2
      abel
  right_inv x := by
    apply Prod.ext
    · rfl
    · change x.2 - s x.1 + s x.1 = x.2
      abel

def meterVector (c : ℂ) : J × J → ℂ :=
  fun p => if p.1 = p.2 then c else 0

theorem meterVector_unit (c : ℂ)
    (hc : (Fintype.card J : ℂ) * (c * star c) = 1) :
    IsUnitVector (meterVector c : J × J → ℂ) := by
  classical
  unfold IsUnitVector
  rw [Fintype.sum_prod_type]
  have hrow (k : J) :
      (∑ l : J, meterVector c (k,l) * star (meterVector c (k,l))) =
        c * star c := by
    rw [Finset.sum_eq_single k]
    · simp [meterVector]
    · intro l _ hl
      have hn : k ≠ l := Ne.symm hl
      simp [meterVector, hn]
    · simp
  simp_rw [hrow]
  simpa [Finset.sum_const, nsmul_eq_mul] using hc

/-- Actual amplitude obtained by local permutations acting on the shared
meter. This has the two physical local matrix factors explicitly. -/
def shiftedReadAmp (c : ℂ) (s t u v : J) : ℂ :=
  ∑ k : J, ∑ l : J,
    permMatrix (translation s) u k *
    permMatrix (translation (-t)) v l * meterVector c (k,l)

theorem shiftedReadAmp_eq (c : ℂ) (s t u v : J) :
    shiftedReadAmp c s t u v = meterAmp c s t u v := by
  classical
  unfold shiftedReadAmp meterAmp
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · by_cases hs : k + s = u <;> by_cases ht : k - t = v
    all_goals
      simp [permMatrix, translation, meterVector, sub_eq_add_neg, eq_comm,
        hs, ht]
  · intro l _ hl
    have hn : k ≠ l := Ne.symm hl
    simp [meterVector, hn]
  · simp

/-- Physical shared-meter branch equality. Uses local permutation
amplitudes, and checks all off-diagonal density entries. -/
theorem shiftedBranch_eq (c : ℂ)
    (hc : (Fintype.card J : ℂ) * (c * star c) = 1)
    (y s t s' t' : J) (z : ℂ) :
    (∑ v : J, shiftedReadAmp c s t (y+v) v *
        star (shiftedReadAmp c s' t' (y+v) v) * z) =
      if s+t=y ∧ s'+t'=y then z else 0 := by
  simp_rw [shiftedReadAmp_eq]
  exact branchEntry_eq c hc y s t s' t' z

end MeterPhysics

#print axioms perm_columns
#print axioms perm_complete
#print axioms projector_columns
#print axioms projectors_complete
#print axioms meterVector_unit
#print axioms shiftedReadAmp_eq
#print axioms shiftedBranch_eq

end Nightfall.ObservationCapacity.Operational
