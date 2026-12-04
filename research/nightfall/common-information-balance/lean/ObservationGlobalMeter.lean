import ObservationMeter

/-!
Global coset-sector proof of the selective instrument. Unlike the earlier
single-sector identity, this theorem checks arbitrary image pairs and every
announced outcome, including cross-coset off-diagonals.
Source candidates only; not elaborated.
-/
namespace Nightfall.ObservationCapacity.Operational

open scoped BigOperators
open Nightfall.ObservationCapacity

variable {H : Type*} [AddCommGroup H]

def cosetSet (J : AddSubgroup H) (s : H) : Set H :=
  {z | z - s ∈ J}

theorem cosetSet_nonempty (J : AddSubgroup H) (s : H) :
    (cosetSet J s).Nonempty :=
  ⟨s, by simp [cosetSet]⟩

theorem cosetSet_eq (J : AddSubgroup H) {s t : H} (h : s - t ∈ J) :
    cosetSet J s = cosetSet J t := by
  ext z
  change z - s ∈ J ↔ z - t ∈ J
  constructor
  · intro hz
    have hh := J.add_mem hz h
    have he : z - s + (s - t) = z - t := by abel
    rwa [he] at hh
  · intro hz
    have hh := J.sub_mem hz h
    have he : z - t - (s - t) = z - s := by abel
    rwa [he] at hh

noncomputable def pickPoint (S : Set H) : H := by
  classical
  exact if h : S.Nonempty then Classical.choose h else 0

theorem pickPoint_mem (S : Set H) (h : S.Nonempty) :
    pickPoint S ∈ S := by
  classical
  unfold pickPoint
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def cosetRep (J : AddSubgroup H) (s : H) : H :=
  pickPoint (cosetSet J s)

theorem cosetRep_mem (J : AddSubgroup H) (s : H) :
    cosetRep J s - s ∈ J :=
  pickPoint_mem _ (cosetSet_nonempty J s)

theorem cosetRep_eq (J : AddSubgroup H) {s t : H} (h : s - t ∈ J) :
    cosetRep J s = cosetRep J t :=
  congrArg pickPoint (cosetSet_eq J h)

noncomputable def residual (J : AddSubgroup H) (s : H) : J :=
  ⟨s - cosetRep J s, by
    have h := J.neg_mem (cosetRep_mem J s)
    have he : -(cosetRep J s - s) = s - cosetRep J s := by abel
    rwa [he] at h⟩

theorem rep_add_residual (J : AddSubgroup H) (s : H) :
    cosetRep J s + (residual J s : H) = s := by
  change cosetRep J s + (s - cosetRep J s) = s
  abel

theorem same_sum_reps (A B : AddSubgroup H)
    (a a' : A) (b b' : B)
    (h : (a : H) + (b : H) = (a' : H) + (b' : H)) :
    cosetRep (A ⊓ B) a = cosetRep (A ⊓ B) a' ∧
    cosetRep (A ⊓ B) b = cosetRep (A ⊓ B) b' := by
  obtain ⟨ha,hb⟩ := same_sum_intersection A B a a' b b' h
  exact ⟨cosetRep_eq _ ha, cosetRep_eq _ hb⟩

theorem rep_sum_residual (J : AddSubgroup H) (a b : H) :
    cosetRep J a + cosetRep J b +
      ((residual J a + residual J b : J) : H) = a + b := by
  have h1 := rep_add_residual J a
  have h2 := rep_add_residual J b
  change cosetRep J a + cosetRep J b +
    ((residual J a : H) + (residual J b : H)) = a + b
  calc
    _ = (cosetRep J a + (residual J a : H)) +
        (cosetRep J b + (residual J b : H)) := by abel
    _ = _ := by rw [h1,h2]

section Global
variable [Fintype H] [DecidableEq H]

/-- After the local coarse readouts, only entries in the same two
coset sectors survive. Sum over the actual relative-sum readout. -/
noncomputable def globalMeterEntry (A B : AddSubgroup H)
    (c : ℂ) (y : H) (a a' : A) (b b' : B) (z : ℂ) : ℂ := by
  classical
  let J := A ⊓ B
  exact if cosetRep J a = cosetRep J a' ∧
      cosetRep J b = cosetRep J b' then
    ∑ w : J, if cosetRep J a + cosetRep J b + (w : H) = y then
      branchEntry c w (residual J a) (residual J b)
        (residual J a') (residual J b') z else 0
    else 0

/-- All-entry equality of the global selective map with the intended
Lüders map, including zero branches and cross-sector off-diagonals. -/
theorem globalMeterEntry_eq (A B : AddSubgroup H)
    (c : ℂ) (hc : (Fintype.card (A ⊓ B : AddSubgroup H) : ℂ) *
      (c * star c) = 1)
    (y : H) (a a' : A) (b b' : B) (z : ℂ) :
    globalMeterEntry A B c y a a' b b' z =
      if (a : H) + (b : H) = y ∧ (a' : H) + (b' : H) = y
      then z else 0 := by
  classical
  let J := A ⊓ B
  let w0 : J := residual J a + residual J b
  have h0 : cosetRep J a + cosetRep J b + (w0 : H) =
      (a : H) + (b : H) := rep_sum_residual J a b
  have h1 := rep_sum_residual J (a' : H) (b' : H)
  unfold globalMeterEntry
  change (if cosetRep J a = cosetRep J a' ∧ cosetRep J b = cosetRep J b' then
    ∑ w : J, if cosetRep J a + cosetRep J b + (w : H) = y then
      branchEntry c w (residual J a) (residual J b)
        (residual J a') (residual J b') z else 0
    else 0) = _
  split_ifs with hcos
  · rcases hcos with ⟨ha,hb⟩
    simp_rw [branchEntry_eq c hc]
    rw [Finset.sum_eq_single w0]
    · have he : residual J a + residual J b = w0 := rfl
      have he' : residual J a' + residual J b' = w0 ↔
          (a' : H) + (b' : H) = (a : H) + (b : H) := by
        constructor
        · intro hh
          rw [← h1, ← h0, ← ha, ← hb, hh]
        · intro hh
          apply Subtype.ext
          have h' := h1
          rw [← ha, ← hb, hh, ← h0] at h'
          exact add_left_cancel h'
      simp only [he, true_and, h0, he']
      by_cases h : (a : H) + (b : H) = y
      · simp [h]
      · simp [h]
    · intro w _ hw
      have hn : residual J a + residual J b ≠ w := by
        intro h
        exact hw h.symm
      simp [hn]
    · simp
  · have hn : ¬ ((a : H) + (b : H) = y ∧ (a' : H) + (b' : H) = y) := by
      rintro ⟨h,h'⟩
      exact hcos (same_sum_reps A B a a' b b' (h.trans h'.symm))
    simp [hn]

end Global

#print axioms cosetSet_eq
#print axioms cosetRep_eq
#print axioms rep_add_residual
#print axioms same_sum_reps
#print axioms globalMeterEntry_eq

end Nightfall.ObservationCapacity.Operational
