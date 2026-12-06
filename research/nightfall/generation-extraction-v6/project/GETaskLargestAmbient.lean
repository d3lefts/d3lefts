import GETaskAmbientExact

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6
open Nightfall.GEv6.SliceCircuit
noncomputable section
variable {W U V A : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype A]
variable [DecidableEq W] [DecidableEq U] [DecidableEq V] [DecidableEq A]
variable [AddCommGroup W] [AddCommGroup U] [AddCommGroup V] [Module (ZMod 2) V]

/-- The largest ambient coset intersection expressed as the actual set
of allowable displacements from each ambient center. -/
def largestAmbientSlice (e : (W × U) ≃+ V) (label : A → V) (n : ℕ) : ℕ :=
  (univ : Finset V).sup (fun z => (univ.filter
    (fun w : W => e (w,0) + z ∈ ambientQueryBall label n)).card)

theorem ambient_slice_eq_covered (e : (W × U) ≃+ V) (label : A → V)
    (n : ℕ) (z : V) :
    (univ.filter (fun w : W => e (w,0) + z ∈ ambientQueryBall label n)) =
      coveredTargets (fun a => e.symm (label a)) n (e.symm z) := by
  ext w
  have he : e (w + (e.symm z).1,(e.symm z).2) = e (w,0) + z := by
    rw [← e.apply_symm_apply z, ← map_add]
    congr 1
    ext <;> simp
  simp only [coveredTargets,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← he, ← mapped_query_ball_eq e label n]
  simp

theorem actual_largest_slice_eq (e : (W × U) ≃+ V) (label : A → V) (n : ℕ) :
    largestAmbientSlice e label n = maxSliceSize (fun a => e.symm (label a)) n := by
  apply le_antisymm
  · unfold largestAmbientSlice
    apply Finset.sup_le
    intro z _
    rw [ambient_slice_eq_covered e label n z]
    exact covered_targets_upper _ n _
  · obtain ⟨u,hu⟩ := max_slice_attains (fun a => e.symm (label a)) n
    rw [← hu]
    unfold largestAmbientSlice
    have hz := Finset.le_sup (f := fun z : V => (univ.filter
       (fun w : W => e (w,0) + z ∈ ambientQueryBall label n)).card)
       (Finset.mem_univ (e (0,u)))
    rw [ambient_slice_eq_covered e label n (e (0,u)), e.symm_apply_apply, covered_targets_card] at hz
    exact hz

theorem first_principles_ambient_task_price (e : (W × U) ≃+ V) (label : A → V)
    (a0 : A) (h0 : label a0 = 0) (n : ℕ) (eps : ℝ) (he : 0 ≤ eps) :
    let p : ℝ := (largestAmbientSlice e label n : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, AmbientFeasible e label n eps P ∧ ambientPriceBits P = c}
      (binaryKL (max p (1-eps)) p / Real.log 2) := by
  rw [actual_largest_slice_eq]
  exact ambient_robust_task_price_exact e label a0 h0 n eps he

theorem first_principles_ambient_zero_failure (e : (W × U) ≃+ V) (label : A → V)
    (a0 : A) (h0 : label a0 = 0) (n : ℕ) :
    let p : ℝ := (largestAmbientSlice e label n : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, AmbientFeasible e label n 0 P ∧ ambientPriceBits P = c}
      (-Real.log p / Real.log 2) := by
  rw [actual_largest_slice_eq]
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hp : ((maxSliceSize (fun a => e.symm (label a)) n : ℝ) / Fintype.card W) ≤ 1 :=
    (div_le_one hn).2 (by exact_mod_cast task_slice_card_le_space (fun a => e.symm (label a)) n)
  simpa [actual_largest_slice_eq, binaryKL,bernoulliKLSplit,max_eq_right hp] using
    first_principles_ambient_task_price e label a0 h0 n 0 le_rfl
end
end Nightfall.GEv6.TaskPricing
