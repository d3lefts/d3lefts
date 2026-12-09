import GESlowLeakObservationCost
import GEAdaptiveRisk
import GEQuadraticQueryTransfer

namespace Nightfall.GEv6
open Finset Classical
noncomputable section
variable {I A S : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype S]

/-- The actual observation model needs a deterministic policy at a fixed
source. This rule transfers a finite randomized acceptance estimator with
a worst-case paid depth and pointwise error bound. It does not assume
that arbitrary low-degree polynomials are quantum acceptance laws. -/
theorem randomized_acceptance_estimator_to_paid_mse
    (p : (I → A) → ℝ) (hp0 : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (f : (I → A) → ℝ) (hf : ∀ x,0≤f x ∧ f x≤1)
    (w : S → ℝ) (hw0 : ∀ s,0≤w s) (hw1 : ∑ s,w s=1)
    (T : S → ReadTree I A) (n : ℕ) (hn : ∀ s,Fits n (T s))
    (ε δ : ℝ) (he : 0≤ε)
    (hs : ∀ x,∑ s,w s*(if ε < abs (f x-evalRead (fun i y => y i) x (T s)) then 1 else 0)≤δ) :
    ∃ t : ReadTree I A,Fits n t ∧ treeLoss (fun i x => x i) f p t≤ε^2+δ := by
  let obs := fun i (x : I → A) => x i
  let U := fun s => QuadraticTransfer.mapStops Mix.clipUnit (T s)
  have hU (s : S) : Fits n (U s) := QuadraticTransfer.map_stops_fits _ n _ (hn s)
  have hEval (x : I → A) (r : ReadTree I A) :
    evalRead obs x (QuadraticTransfer.mapStops Mix.clipUnit r)=Mix.clipUnit (evalRead obs x r) := by
    induction r with
    | stop => rfl
    | read i next ih => exact ih (x i)
  have hloc (x : I → A) : (∑ s,w s*(f x-evalRead obs x (U s))^2)≤ε^2+δ := by
    calc
      _ ≤ ∑ s,w s*(ε^2+(if ε < abs (f x-evalRead obs x (T s)) then 1 else 0)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
          change (f x-evalRead obs x (QuadraticTransfer.mapStops Mix.clipUnit (T s)))^2 ≤ _
          rw [hEval]
          exact Mix.clipped_squared_loss_le _ _ _ (hf x).1 (hf x).2 he) (hw0 s)
      _ = ε^2+(∑ s,w s*(if ε < abs (f x-evalRead obs x (T s)) then 1 else 0)) := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw1,one_mul]
      _ ≤ _ := add_le_add le_rfl (hs x)
  have hmean : (∑ s,w s*treeLoss obs f p (U s))≤ε^2+δ := by
    simp_rw [treeLoss_eq_original_mse,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x,p x*(∑ s,w s*(f x-evalRead obs x (U s))^2) := by
        apply sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        exact sum_congr rfl fun s _ => by ring
      _ ≤ ∑ x,p x*(ε^2+δ) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hloc x) (hp0 x)
      _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
  exact ⟨bestTree obs f n p,(bestTree_spec obs f n p hp0).1,
    (randomized_risk_bound obs f p n hp0 w hw0 hw1 U hU).trans hmean⟩

end
end Nightfall.GEv6
