import GEKeyBornCopies
import GEKeyStateMix

namespace Nightfall.GEv6.FullRank
open Matrix Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensor_copies_psd {ρ : Sq (I × J)} (hρ : ρ.PosSemidef) :
    ∀ n, (tensorCopies ρ n).PosSemidef
  | 0 => .one
  | n+1 => (hρ.kronecker (tensor_copies_psd hρ n)).submatrix splitSite

theorem continuous_state_mix (ρ σ : Sq (I × J)) :
    Continuous (stateMix ρ σ) := by
  unfold stateMix
  fun_prop

theorem zero_state_mix (ρ σ : Sq (I × J)) : stateMix ρ σ 0 = ρ := by
  simp [stateMix]

/-- Evaluate a fixed number of tensor copies continuously as a function of
the one-copy state. No bound uniform in the number of copies is needed. -/
theorem continuous_tensor_copies_entry
    (n : ℕ) (x y : Paired I J n) :
    Continuous (fun ρ : Sq (I × J) => tensorCopies ρ n x y) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      change Continuous (fun ρ : Sq (I × J) =>
        ρ (splitSite x).1 (splitSite y).1 *
          tensorCopies ρ n (splitSite x).2 (splitSite y).2)
      have hp : Continuous (fun ρ : Sq (I × J) => ρ (splitSite x).1 (splitSite y).1) := by
        fun_prop
      exact hp.mul (ih _ _)

theorem continuous_tensor_copy_born_moment (n : ℕ)
    (E : Sq (Fin n → I)) (F : Sq (Fin n → J)) :
    Continuous (fun ρ : Sq (I × J) => jointTrace (tensorCopies ρ n) E F) := by
  simp only [jointTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact continuous_finsetSum _ (fun x _ =>
    continuous_finsetSum _ (fun y _ =>
      (continuous_tensor_copies_entry n x y).mul continuous_const))

theorem smooth_copy_born_moment_tendsto (ρ σ : Sq (I × J)) (n : ℕ)
    (E : Sq (Fin n → I)) (F : Sq (Fin n → J)) :
    Tendsto (fun t => jointTrace (tensorCopies (stateMix ρ σ t) n) E F)
      (𝓝[Set.Ioi 0] 0) (𝓝 (jointTrace (tensorCopies ρ n) E F)) := by
  have hc : Continuous (fun t => jointTrace (tensorCopies (stateMix ρ σ t) n) E F) :=
    (continuous_tensor_copy_born_moment n E F).comp (continuous_state_mix ρ σ)
  simpa only [Function.comp_apply, zero_state_mix] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end
end Nightfall.GEv6.FullRank
