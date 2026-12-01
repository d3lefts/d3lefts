import CausalObservationMeanLower

/-! Exact finite-law cap and joint-error composition for Causal Observation v1.
These lemmas use the actual distribution on sample points; the coupling between
the capped and uncapped history-selected policies remains a separate proof. -/
namespace Nightfall.CausalObservation
open Finset
open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Fintype T]

noncomputable def eventMass (w : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then w x else 0

noncomputable def expectedCount (w : Ω → ℝ) (N : Ω → ℕ) : ℝ :=
  ∑ x, w x * (N x : ℝ)

theorem eventMass_le_one (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (E : Ω → Prop) :
    eventMass w E ≤ 1 := by
  classical
  unfold eventMass
  rw [← hs]
  apply Finset.sum_le_sum
  intro x hx
  split_ifs
  · exact le_rfl
  · exact hw x

theorem eventMass_mono (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (E F : Ω → Prop) (h : ∀ x, E x → F x) :
    eventMass w E ≤ eventMass w F := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : E x
  · simp [he, h x he]
  · by_cases hf : F x
    · simp [he,hf,hw x]
    · simp [he,hf]

theorem eventMass_union (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (E F : Ω → Prop) :
    eventMass w (fun x => E x ∨ F x) ≤ eventMass w E+eventMass w F := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hw x]

theorem eventMass_iUnion (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (E : T → Ω → Prop) (S : Finset T) :
    eventMass w (fun x => ∃ t ∈ S, E t x) ≤ ∑ t ∈ S, eventMass w (E t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [eventMass]
  | @insert t S ht ih =>
    rw [Finset.sum_insert ht]
    have hEq : (fun x => ∃ j ∈ insert t S, E j x) =
        (fun x => E t x ∨ ∃ j ∈ S, E j x) := by
      funext x
      apply propext
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨j,hj,hE⟩
        rcases hj with rfl | hj
        · exact Or.inl hE
        · exact Or.inr ⟨j,hj,hE⟩
      · rintro (hE | ⟨j,hj,hE⟩)
        · exact ⟨t,Or.inl rfl,hE⟩
        · exact ⟨j,Or.inr hj,hE⟩
    rw [hEq]
    exact (eventMass_union w hw _ _).trans (add_le_add_left ih _)

/-- Exact deterministic cap-abort probability, including the m+1 denominator. -/
theorem abort_mass_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (N : Ω → ℕ) (m : ℕ)
    (Q : ℝ) (hQ : expectedCount w N ≤ Q) :
    eventMass w (fun x => m < N x) ≤ min 1 (Q/(m+1 : ℝ)) := by
  classical
  apply le_min (eventMass_le_one w hw hs _)
  have hp : 0 < (m+1 : ℝ) := by positivity
  rw [le_div_iff₀ hp]
  calc
    eventMass w (fun x => m < N x)*(m+1 : ℝ)
        = ∑ x, (if m < N x then w x else 0)*(m+1 : ℝ) := by
          unfold eventMass
          rw [Finset.sum_mul]
    _ ≤ expectedCount w N := by
      unfold expectedCount
      apply Finset.sum_le_sum
      intro x hx
      by_cases h : m < N x
      · have hN : (m+1 : ℝ) ≤ (N x : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        simp only [if_pos h]
        exact mul_le_mul_of_nonneg_left hN (hw x)
      · simp [h, mul_nonneg (hw x) (show (0 : ℝ) ≤ N x by positivity)]
    _ ≤ Q := hQ

/-- Finite-law Chebyshev bound for each actual target-estimate error. -/
theorem squared_error_tail (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (e : Ω → ℝ) (eps tau : ℝ) (heps : 0 < eps)
    (hrisk : ∑ x, w x*(e x)^2 ≤ tau) :
    eventMass w (fun x => eps < |e x|) ≤ tau/eps^2 := by
  classical
  rw [le_div_iff₀ (show 0 < eps^2 by positivity)]
  calc
    eventMass w (fun x => eps < |e x|)*eps^2 =
        ∑ x, (if eps < |e x| then w x else 0)*eps^2 := by
          unfold eventMass
          rw [Finset.sum_mul]
    _ ≤ ∑ x, w x*(e x)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h : eps < |e x|
      · have hh : eps^2 ≤ (e x)^2 := by
          have h' : 0 ≤ |e x| := abs_nonneg _
          have hm := mul_nonneg (sub_nonneg.mpr (le_of_lt h)) (add_nonneg h' (le_of_lt heps))
          rw [show (|e x| - eps)*(|e x| + eps) = |e x|^2-eps^2 by ring, sq_abs] at hm
          linarith
        simp only [if_pos h]
        exact mul_le_mul_of_nonneg_left hh (hw x)
      · simp [h, mul_nonneg (hw x) (sq_nonneg (e x))]
    _ ≤ tau := hrisk

/-- Actual union of deadline errors. Off the abort event, the errors of the
capped policy must agree with the uncapped policy on the same sample. -/
theorem capped_joint_tail (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (N : Ω → ℕ) (m : ℕ) (Q : ℝ)
    (hQ : expectedCount w N ≤ Q)
    (e capped : T → Ω → ℝ) (eps tau : T → ℝ)
    (heps : ∀ t, 0 < eps t)
    (hrisk : ∀ t, ∑ x, w x*(e t x)^2 ≤ tau t)
    (hc : ∀ t x, N x ≤ m → capped t x = e t x) :
    eventMass w (fun x => ∃ t, eps t < |capped t x|) ≤
      min 1 (min 1 (Q/(m+1 : ℝ)) + ∑ t, tau t/(eps t)^2) := by
  classical
  apply le_min (eventMass_le_one w hw hs _)
  have hcontain : ∀ x, (∃ t, eps t < |capped t x|) →
      m < N x ∨ ∃ t ∈ (Finset.univ : Finset T), eps t < |e t x| := by
    intro x hx
    rcases hx with ⟨t,ht⟩
    by_cases h : m < N x
    · exact Or.inl h
    · right
      exact ⟨t,Finset.mem_univ _,by simpa [hc t x (Nat.le_of_not_gt h)] using ht⟩
  exact (eventMass_mono w hw _ _ hcontain).trans
    ((eventMass_union w hw _ _).trans
      (add_le_add (abort_mass_le w hw hs N m Q hQ)
        ((eventMass_iUnion w hw (fun t x => eps t < |e t x|) Finset.univ).trans
          (Finset.sum_le_sum fun t _ => squared_error_tail w hw (e t) (eps t) (tau t)
            (heps t) (hrisk t)))))

end Nightfall.CausalObservation
