import GEMixWynerComposition

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Nightfall.GEv6
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Classical
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X]

/-- This is only the transfer step, not a proof of the external
multiplicative converse. Clipping the physical acceptance inverse
preserves the original coordinate read set and its worst-case depth. -/
def mapStops {A : Type} (g : ℝ → ℝ) : ReadTree I A → ReadTree I A
  | .stop a => .stop (g a)
  | .read i next => .read i (fun a => mapStops g (next a))

theorem map_stops_fits {A : Type} (g : ℝ → ℝ) (n : ℕ) :
    ∀ r : ReadTree I A, Fits n r → Fits n (mapStops g r) := by
  induction n with
  | zero =>
    intro r hr
    cases r with
    | stop => trivial
    | read => exact False.elim hr
  | succ n ih =>
    intro r hr
    cases r with
    | stop => trivial
    | read i next => exact fun a => ih _ (hr a)

theorem clipped_affine_inverse_mse (μ f est : X → ℝ) (c τ : ℝ)
    (hμ : ∀ x,0 ≤ μ x) (hf : ∀ x,0 ≤ f x ∧ f x ≤ 1)
    (hc : 0 < c)
    (he : (∑ x,μ x * (c*f x+(1-c)/2-est x)^2) ≤ c^2*τ) :
    (∑ x,μ x * (f x - Mix.clipUnit ((est x-(1-c)/2)/c))^2) ≤ τ := by
  have hc2 : 0 < c^2 := by positivity
  have hcl (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
      (a-Mix.clipUnit b)^2 ≤ (a-b)^2 := by
    unfold Mix.clipUnit
    by_cases hn : b < 0
    · rw [min_eq_right (by linarith),max_eq_left hn.le]
      nlinarith [mul_nonneg ha.1 (neg_nonneg.mpr hn.le),sq_nonneg b]
    · by_cases hp : 1 < b
      · rw [min_eq_left hp.le,max_eq_right (by norm_num)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hp.le),
          sq_nonneg (b-1)]
      · rw [min_eq_right (le_of_not_gt hp),max_eq_right (le_of_not_gt hn)]
  calc
    _ ≤ ∑ x, μ x * (f x-(est x-(1-c)/2)/c)^2 := by
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hcl _ _ (hf x)) (hμ x)
    _ = (∑ x,μ x * (c*f x+(1-c)/2-est x)^2) / c^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      field_simp [hc.ne']
      <;> ring
    _ ≤ τ := (div_le_iff₀ hc2).2 (by simpa [mul_comm] using he)

theorem quadratic_coset_rescaled_budget (n : ℕ) (B c τ : ℝ)
    (hc : 0 < c) (hτ : 0 < τ) 
    (q k : ℕ)
    (hp : (q : ℝ) ≤ Real.log (n+1)/(2*(c^2*τ/2)*Real.log 2))
    (hk : 2*(k:ℝ) ≤ 4*B/(c^2*τ/2)+2) :
    ((q+2*k:ℕ):ℝ) ≤ (Real.log (n+1)/Real.log 2+8*B)/(c^2*τ)+2 := by
  have hcτ : 0 < c^2*τ := by positivity
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp' : (q:ℝ) ≤ (Real.log (n+1)/Real.log 2)/(c^2*τ) := by
    convert hp using 1
    field_simp [hcτ.ne', hln.ne',hc.ne',hτ.ne']
    <;> ring
  have hk' : 2*(k:ℝ) ≤ 8*B/(c^2*τ)+2 := by
    convert hk using 1
    field_simp [hcτ.ne',hc.ne',hτ.ne']
    <;> ring
  rw [add_div]
  push_cast
  linarith

end
end Nightfall.GEv6.QuadraticTransfer
