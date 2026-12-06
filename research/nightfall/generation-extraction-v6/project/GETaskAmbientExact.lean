import GETaskPricingExact
import GETaskAmbientSplit

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6
open Nightfall.GEv6.SliceCircuit
noncomputable section
variable {W U V A : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype A]
variable [DecidableEq W] [DecidableEq U] [DecidableEq V] [DecidableEq A]
variable [AddCommGroup W] [AddCommGroup U] [AddCommGroup V] [Module (ZMod 2) V]

def relabelCenter (e : (W × U) ≃+ V) (P : W × (W × U) → ℝ) : W × V → ℝ :=
  fun v => P (v.1,e.symm v.2)

theorem relabel_center_left (e : (W × U) ≃+ V) (P : W × (W × U) → ℝ) (w : W) :
    ∑ z, relabelCenter e P (w,z) = ∑ z, P (w,z) :=
  Equiv.sum_comp e.symm.toEquiv (fun z => P (w,z))

theorem relabel_center_total (e : (W × U) ≃+ V) (P : W × (W × U) → ℝ) :
    ∑ v, relabelCenter e P v = ∑ v, P v := by
  simp only [Fintype.sum_prod_type, relabel_center_left]

theorem relabel_center_independent (e : (W × U) ≃+ V) (P : W × (W × U) → ℝ) :
    taskIndependentLaw (relabelCenter e P) = relabelCenter e (taskIndependentLaw P) := rfl

theorem relabel_center_kl (e : (W × U) ≃+ V) (P Q : W × (W × U) → ℝ) :
    Nightfall.GEv6.Extraction.klDiv (relabelCenter e P) (relabelCenter e Q) =
      Nightfall.GEv6.Extraction.klDiv P Q := by
  unfold Nightfall.GEv6.Extraction.klDiv
  exact relabel_center_total e (fun z => P z * (Real.log (P z)-Real.log (Q z)))

def AmbientFeasible (e : (W × U) ≃+ V) (label : A → V) (n : ℕ)
    (eps : ℝ) (P : W × V → ℝ) : Prop :=
  (∀ v, 0 ≤ P v) ∧ (∑ v, P v = 1) ∧
  (∀ x, ∑ z, P (x,z) = (Fintype.card W : ℝ)⁻¹) ∧
  1 - eps ≤ eventMass
    (fun v : W × V => decide (e (v.1,0) + v.2 ∈ ambientQueryBall label n)) true P

theorem relabel_center_success (e : (W × U) ≃+ V) (label : A → V) (n : ℕ)
    (P : W × (W × U) → ℝ) :
    eventMass (fun v : W × V => decide (e (v.1,0) + v.2 ∈ ambientQueryBall label n)) true
      (relabelCenter e P) =
    eventMass (fun v : W × (W × U) =>
      decide (v.1 ∈ coveredTargets (fun a => e.symm (label a)) n v.2)) true P := by
  unfold eventMass
  let F := eventPart (fun v : W × (W × U) =>
    decide (v.1 ∈ coveredTargets (fun a => e.symm (label a)) n v.2)) true P
  change _ = ∑ v,F v
  rw [← relabel_center_total e F]
  apply Finset.sum_congr rfl
  intro v _
  have h : (e (v.1,0) + v.2 ∈ ambientQueryBall label n) ↔
      v.1 ∈ coveredTargets (fun a => e.symm (label a)) n (e.symm v.2) := by
    simp only [coveredTargets,Finset.mem_filter,Finset.mem_univ,true_and]
    change (e (v.1,0) + v.2 ∈ ambientQueryBall label n) ↔
      (v.1 + (e.symm v.2).1,(e.symm v.2).2) ∈ queryBall _ _
    have hh : e (v.1 + (e.symm v.2).1,(e.symm v.2).2) = e (v.1,0) + v.2 := by
      rw [← e.apply_symm_apply v.2, ← map_add]
      congr 1
      ext <;> simp
    rw [← hh, ← mapped_query_ball_eq e label n]
    simp
  by_cases he : e (v.1,0) + v.2 ∈ ambientQueryBall label n
  · simp [F,eventPart,relabelCenter,he,h.mp he]
  · have hr : v.1 ∉ coveredTargets (fun a => e.symm (label a)) n (e.symm v.2) := fun hx => he (h.mpr hx)
    simp [F,eventPart,relabelCenter,he,hr]

theorem relabel_center_feasible_iff (e : (W × U) ≃+ V) (label : A → V)
    (n : ℕ) (eps : ℝ) (P : W × (W × U) → ℝ) :
    AmbientFeasible e label n eps (relabelCenter e P) ↔
      FeasibleTaskLaw (fun a => e.symm (label a)) n eps P := by
  unfold AmbientFeasible FeasibleTaskLaw
  simp_rw [relabel_center_total,relabel_center_left,relabel_center_success]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨?_,h⟩
    intro v
    simpa [relabelCenter] using hn (v.1,e v.2)
  · rintro ⟨hn,h⟩
    exact ⟨fun v => hn (v.1,e.symm v.2),h⟩

def ambientPriceBits (P : W × V → ℝ) : ℝ :=
  Nightfall.GEv6.Extraction.klDiv P (taskIndependentLaw P) / Real.log 2

theorem relabel_center_price (e : (W × U) ≃+ V) (P : W × (W × U) → ℝ) :
    ambientPriceBits (relabelCenter e P) = taskPriceBits P := by
  rw [ambientPriceBits, relabel_center_independent, relabel_center_kl, taskPriceBits]

/-- Exact cost with a center ranging over the unsplit ambient space. -/
theorem ambient_robust_task_price_exact (e : (W × U) ≃+ V) (label : A → V)
    (a0 : A) (h0 : label a0 = 0) (n : ℕ) (eps : ℝ) (he : 0 ≤ eps) :
    let p : ℝ := (maxSliceSize (fun a => e.symm (label a)) n : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, AmbientFeasible e label n eps P ∧ ambientPriceBits P = c}
      (binaryKL (max p (1-eps)) p / Real.log 2) := by
  have h := robust_task_price_exact (fun a => e.symm (label a)) a0
    (by simp [h0]) n eps he
  have hs : {c : ℝ | ∃ P, AmbientFeasible e label n eps P ∧ ambientPriceBits P = c} =
    {c : ℝ | ∃ P, FeasibleTaskLaw (fun a => e.symm (label a)) n eps P ∧ taskPriceBits P = c} := by
    ext c
    constructor
    · rintro ⟨Q,hQ,hc⟩
      let P := fun v : W × (W × U) => Q (v.1,e v.2)
      have heP : relabelCenter e P = Q := by
        funext v
        simp [relabelCenter,P]
      refine ⟨P,(relabel_center_feasible_iff e label n eps P).mp (heP.symm ▸ hQ),?_⟩
      rw [← relabel_center_price e P, heP,hc]
    · rintro ⟨P,hP,hc⟩
      exact ⟨relabelCenter e P,(relabel_center_feasible_iff e label n eps P).mpr hP,
        (relabel_center_price e P).trans hc⟩
  rw [hs]
  exact h

end
end Nightfall.GEv6.TaskPricing
