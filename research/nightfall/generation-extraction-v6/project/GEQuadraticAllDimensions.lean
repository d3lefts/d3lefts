import GEQuadraticObservationEndpoint

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.Mix
noncomputable section

/-- The zero-coordinate case is genuinely free, with no use of the
artificial identity phase as a charged coordinate. -/
theorem no_coordinate_observation_cost (p : (Fin 0 → Bool) → ℝ) (d : ℕ)
    (τ : ℝ) (hτ : 0≤τ) : ObservationCostAt p d τ 0 := by
  intro f hf hd
  let x0 : Fin 0 → Bool := fun _ => false
  refine ⟨.stop (f x0),trivial,?_⟩
  rw [treeLoss_eq_original_mse]
  have hu (x : Fin 0 → Bool) : x=x0 := funext fun i => Fin.elim0 i
  have hzeros : ∑ x,p x * (f x-evalRead (fun i (y : Fin 0 → Bool) => y i) x (.stop (f x0)))^2 = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp only [evalRead,hu x,sub_self,zero_pow two_ne_zero,mul_zero]
  rwa [hzeros]

theorem bounded_quadratic_uniform_observation_all_dimensions {n : ℕ}
    (C : Submodule (ZMod 2) (Word n)) (τ : ℝ) (hτ : 0<τ) :
    let p := fun (_ : C) => 1/(Fintype.card C:ℝ)
    let W := fun y : C => actualBoolWord y.val
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (sliceMass W p) 2 τ k} q ∧
      (q:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(2*quadraticConverseScale^2*τ)) := by
  cases n with
  | zero =>
    dsimp only
    refine ⟨0,⟨no_coordinate_observation_cost _ 2 τ hτ.le,fun _ _ => Nat.zero_le _⟩,?_⟩
    simp
  | succ n =>
    exact bounded_quadratic_uniform_observation_cost C τ hτ

end
end Nightfall.GEv6.QuadraticTransfer
