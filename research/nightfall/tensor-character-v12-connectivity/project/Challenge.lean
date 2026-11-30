import Models

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
set_option maxHeartbeats 10000000
theorem span_sum_compl {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (A : Finset I) :
    rowSpan p A ⊔ rowSpan p Aᶜ = Submodule.span F2 (Set.range p) := by sorry

theorem relation_split_iff_disjoint {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (A : Finset I) :
    Splits p A ↔ Disjoint (rowSpan p A) (rowSpan p Aᶜ) := by sorry

theorem relation_split_iff_rank_additive {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] (p : I → P → F2) (A : Finset I) :
    Splits p A ↔ rowRank p =
      Module.finrank F2 (rowSpan p A) + Module.finrank F2 (rowSpan p Aᶜ) := by sorry

theorem connected_iff_rank_connected {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] (p : I → P → F2) :
    Connected p ↔ ∀ A : Finset I, A.Nonempty → A ≠ univ →
      rowRank p ≠ Module.finrank F2 (rowSpan p A) +
        Module.finrank F2 (rowSpan p Aᶜ) := by sorry

theorem independent_relation_splits {I P : Type*} [Fintype I]
    (p : I → P → F2) (hi : LinearIndependent F2 p) (A : Finset I) :
    Splits p A := by sorry

theorem connected_rank_strict {I P : Type*} [Fintype I] [DecidableEq I]
    (p : I → P → F2) (h : Connected p)
    (hcard : 1 < Fintype.card I) : rowRank p < Fintype.card I := by sorry

end Nightfall.TensorCharacterV12.Wave4
