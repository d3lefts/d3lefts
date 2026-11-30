import LogSupport
namespace Nightfall.TensorCharacterV12.ActualLog
open Finset
open Nightfall.TensorCharacterV12.Wave5
set_option maxHeartbeats 15000000
theorem rowSpan_mono {I P : Type*} (p : I → P → F2) (A B : Finset I) (h : A ⊆ B) :
    rowSpan p A ≤ rowSpan p B := by sorry

theorem primitive_union_iff {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    Primitive p (A ∪ B) ↔ Primitive p A ∧ Primitive p B := by sorry

theorem indicator_factor {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    ind p (A ∪ B) = ind p A * ind p B := by sorry

theorem mobius_disjoint_factor {I : Type*} [DecidableEq I] (f g h : Finset I → ℚ)
    (A B : Finset I) (hd : Disjoint A B)
    (hh : ∀ U ⊆ A, ∀ V ⊆ B, h (U ∪ V) = f U * g V) :
    mobiusQ h (A ∪ B) = mobiusQ f A * mobiusQ g B := by sorry

theorem weight_factor {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (hd : Disjoint A B)
    (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    ∀ U ⊆ A, ∀ V ⊆ B, w p (U ∪ V) = w p U*w p V := by sorry

theorem weight_empty {I G : Type*} [DecidableEq I] [AddCommGroup G] (p : I → G) : w p ∅ = 1 := by sorry

theorem actual_log_disconnected {I P : Type*} [DecidableEq I]
    (p : I → P → F2) (A B : Finset I) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hspan : Disjoint (rowSpan p A) (rowSpan p B)) :
    squareCoeff (PowerSeries.logOf (wSeries (w p) (A ∪ B))) (A ∪ B) = 0 := by sorry

theorem mobiusQ_const_one {I : Type*} [DecidableEq I] (S : Finset I) (hS : S.Nonempty) :
    mobiusQ (fun _ => 1) S = 0 := by sorry

theorem weight_primitive_zero {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (hS : S.Nonempty) (hp : Primitive p S) :
    w p S = 0 := by sorry

theorem primitive_series_one {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (p : I → G) (S : Finset I) (hp : Primitive p S) :
    wSeries (w p) S = 1 := by sorry
end Nightfall.TensorCharacterV12.ActualLog
