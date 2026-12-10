import ExtendedStatements
import CoreProof

namespace BranchMagic

theorem smooth_transcript : smoothTranscript := by
  intro X inst instC T select h n
  obtain ⟨hsel, hstep⟩ := h
  induction n with
  | zero =>
    apply continuous_pi
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    have hh : Continuous (fun x : X => (⟨T n x, ⟨x, rfl⟩⟩ : Set.range (T n))) :=
      ih.subtype_mk _
    have hs := (hsel n).comp hh
    have hr : Continuous (fun x : X => (select n ⟨T n x, ⟨x, rfl⟩⟩) x) := by
      exact continuous_eval.comp (hs.prodMk continuous_id)
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hstep, Fin.cons_zero] using hr
    · have hj : Continuous (fun x : X => T n x j) := (continuous_apply j).comp ih
      simpa only [hstep, Fin.cons_succ] using hj

theorem smooth_questionnaire : smoothQuestionnaire := by
  intro X inst instC T select h n
  have hc := smooth_transcript X T select h n
  refine ⟨fun i => ⟨fun x => T n x i, (continuous_apply i).comp hc⟩, ?_⟩
  intro x
  rfl

theorem three_rectangles : threeRectangles := by
  intro V G instV instG hd ζ c w v1 v2 hc h1 h2 h3
  have ha : (v1 + v2) + (w + v2) = w + v1 := by
    calc
      _ = (w + v1) + (v2 + v2) := by abel
      _ = _ := by rw [hd, add_zero]
  have hb : (v1 + v2) + v2 = v1 := by rw [add_assoc, hd, add_zero]
  have hd1 : (w + v1) + v1 = w := by rw [add_assoc, hd, add_zero]
  have hd3 : (w + (v1 + v2)) + (v1 + v2) = w := by rw [add_assoc, hd, add_zero]
  have hrel :
      phaseRect ζ (v1 + v2) (w + v2) v2 *
        phaseRect ζ 0 (w + (v1 + v2)) (v1 + v2) =
          phaseRect ζ 0 (w + v1) v1 := by
    simp only [phaseRect, zero_add, ha, hb, hd1, hd3, add_assoc w v1 v2]
    have cancel (a b d e f g : G) :
        (a * b⁻¹ * d⁻¹ * e) * (f * e⁻¹ * a⁻¹ * g) = f * b⁻¹ * d⁻¹ * g := by
      calc
        _ = (a * a⁻¹) * (e * e⁻¹) * (f * b⁻¹ * d⁻¹ * g) := by ac_rfl
        _ = _ := by simp
    exact cancel (ζ (v1 + v2)) (ζ (w + v1)) (ζ v1)
      (ζ (w + (v1 + v2))) (ζ 0) (ζ w)
  rw [h2, h3, h1] at hrel
  have hh : c * c = c * 1 := by simpa only [mul_one] using hrel
  exact hc (mul_left_cancel hh)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_distance : seedDistance := by
  unfold seedDistance
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_light_cross : seedLightCross := by
  unfold seedLightCross
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_forced_kernels : seedForcedKernels := by
  unfold seedForcedKernels
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_alternating : seedAlternating := by
  unfold seedAlternating
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_coset_coordinate : seedCosetCoordinate := by
  unfold seedCosetCoordinate
  decide

end BranchMagic
