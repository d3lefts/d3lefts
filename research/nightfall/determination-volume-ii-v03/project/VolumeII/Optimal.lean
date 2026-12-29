import VolumeII.Scan
namespace VolumeII.Cuts
set_option maxHeartbeats 7500000
set_option maxRecDepth 8192

theorem every_five : ∀ F : Finset L, F.card = 5 → 6 ≤ scan F ∅ shortWord := by
  decide +kernel

theorem schedules_5 : robust 5 (examplePlan 5) := by
  have h : Safe 6 shortWord := by
    intro vs e l F k
    exact check_scan (by decide) F (every_five F k) vs e l
  intro a
  fin_cases a
  · exact h
  · change Safe 6 (omitPhase 1 (examplePlan 5))
    rw [show omitPhase 1 (examplePlan 5) = shortWord by decide +kernel]
    exact h
  · exact last_projection

theorem theorem20_1 (z : ℕ) (hz : z ≤ 5) :
    (∃ w : Plan, robust z w ∧ w.length = price z) ∧
    (∀ w : Plan, robust z w → price z ≤ w.length) := by
  refine ⟨⟨examplePlan z,?_,?_⟩,theorem20_lower z hz⟩
  · by_cases h : z ≤ 4
    · exact schedules_0_4 z h
    · rw [show z = 5 by omega]; exact schedules_5
  · interval_cases z <;> decide +kernel
end VolumeII.Cuts
