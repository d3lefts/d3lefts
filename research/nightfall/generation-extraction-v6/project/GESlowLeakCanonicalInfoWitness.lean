import GESlowLeakActualDepthWindow

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {I A T : Type} [Fintype I] [Fintype A] [Fintype T] [DecidableEq I] [DecidableEq A]

theorem fixedAssignmentLeakMax_mono (w : T → ℝ) (Q : T → (I → A) → ℝ)
    {j n : ℕ} (h : j ≤ n) :
    fixedAssignmentLeakMax j w Q ≤ fixedAssignmentLeakMax n w Q := by
  classical
  apply csSup_le
  · exact ⟨0, by simp [fixedAssignmentLeakValues]⟩
  · intro a ha
    unfold fixedAssignmentLeakValues at ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact fixedAssignmentLeakMax_nonnegative n w Q
    · obtain ⟨⟨F,i⟩, rfl⟩ := Set.mem_range.mp ha
      dsimp only
      split
      next hF =>
        exact fixedAssignmentReadInfo_le_max n w Q F i (hF.1.trans_le h) hF.2.1 hF.2.2
      next _ => exact fixedAssignmentLeakMax_nonnegative n w Q

/-- The actual fixed-assignment leakage profile qualifies for the printed
integer Lemma I witness, including at a stronger variance margin. -/
theorem slow_leak_actual_integer_witness (w : T → ℝ) (Q : T → (I → A) → ℝ)
    (Q0 : ℕ) (γ γ' : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ γ')
    (hρ : 0 < fixedAssignmentLeakMax Q0 w Q)
    (hQ0 : 2*γ/fixedAssignmentLeakMax Q0 w Q ≤ (Q0:ℝ)) :
    ∀ m < ⌈2*γ/fixedAssignmentLeakMax Q0 w Q⌉₊,
      (∑ j ∈ range m, fixedAssignmentLeakMax (j+1) w Q) < 2*γ' := by
  have hh := slow_leak_admits_integer_witness (fun j => fixedAssignmentLeakMax (j+1) w Q)
    Q0 (fixedAssignmentLeakMax Q0 w Q) γ hρ hγ hQ0
    (fun j hj => fixedAssignmentLeakMax_mono w Q (by omega))
  intro m hm
  exact (hh m hm).trans_le (by linarith)

end
end Nightfall.GEv6
