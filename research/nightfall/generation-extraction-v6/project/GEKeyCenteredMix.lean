import GEKeyStateMix
import GEKeyPSDTrace

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped ComplexOrder
noncomputable section
variable {D : Type*} [Fintype D] [DecidableEq D]

def traceMean (ρ X : Sq D) : ℂ := (ρ * X).trace

def centerAtState (ρ X : Sq D) : Sq D := X - traceMean ρ X • 1

theorem trace_pair_sub_first (ρ X Y Z : Sq D) :
    tracePair ρ (X-Y) Z = tracePair ρ X Z - tracePair ρ Y Z := by
  simp only [tracePair, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub]

theorem trace_pair_sub_second (ρ X Y Z : Sq D) :
    tracePair ρ X (Y-Z) = tracePair ρ X Y - tracePair ρ X Z := by
  simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub]

theorem trace_pair_one_left (ρ X : Sq D) : tracePair ρ 1 X = traceMean ρ X := by
  simp [tracePair, traceMean]

theorem trace_pair_one_right (ρ X : Sq D) (hh : ρ.IsHermitian) :
    tracePair ρ X 1 = star (traceMean ρ X) := by
  rw [← trace_pair_one_left, trace_pair_swap hh]

theorem trace_pair_center_state (ρ X Y : Sq D) (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    tracePair ρ (centerAtState ρ X) (centerAtState ρ Y) =
      tracePair ρ X Y - star (traceMean ρ X) * traceMean ρ Y := by
  have hs (a b : ℂ) (A B : Sq D) := trace_pair_smul ρ A B a b
  have hsL (a : ℂ) (B : Sq D) : tracePair ρ (a • 1) B = star a * tracePair ρ 1 B := by
    simpa using hs a 1 1 B
  have hsR (b : ℂ) (A : Sq D) : tracePair ρ A (b • 1) = b * tracePair ρ A 1 := by
    simpa using hs 1 b A 1
  have h1 : tracePair ρ 1 1 = 1 := by simp [tracePair, ht]
  unfold centerAtState
  rw [trace_pair_sub_first, trace_pair_sub_second, trace_pair_sub_second,
    hsR (traceMean ρ Y) X, hsL (traceMean ρ X) Y,
    hsL (traceMean ρ X) (traceMean ρ Y • 1), hsR (traceMean ρ Y) 1,
    trace_pair_one_right ρ X hh, trace_pair_one_left ρ Y, h1]
  ring

theorem adjoint_mul_self_trace_nonnegative (ρ X : Sq D) (hρ : ρ.PosSemidef) :
    0 ≤ (tracePair ρ X X).re :=
  (RCLike.nonneg_iff.mp (born_psd_pair_nonnegative hρ
    (Matrix.posSemidef_conjTranspose_mul_self X))).1

theorem trace_mean_center_other (ρ σ X : Sq D) (ht : ρ.trace = 1) :
    traceMean ρ (centerAtState σ X) = traceMean ρ X - traceMean σ X := by
  simp [traceMean, centerAtState, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ht]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem trace_pair_state_mix (ρ σ X Y : Sq (I × J)) (t : ℝ) :
    tracePair (stateMix ρ σ t) X Y =
      ((1-t : ℝ) : ℂ)*tracePair ρ X Y + (t : ℂ)*tracePair σ X Y := by
  simp [stateMix, tracePair, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

theorem centered_pair_state_mix (ρ σ X Y : Sq (I × J)) (t : ℝ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hm : (stateMix ρ σ t).IsHermitian)
    (htρ : ρ.trace = 1) (htσ : σ.trace = 1) :
    let τ := stateMix ρ σ t
    tracePair τ (centerAtState τ X) (centerAtState τ Y) =
      ((1-t : ℝ) : ℂ)*tracePair ρ (centerAtState ρ X) (centerAtState ρ Y) +
      (t : ℂ)*tracePair σ (centerAtState σ X) (centerAtState σ Y) +
      (t : ℂ)*((1-t : ℝ) : ℂ)*star (traceMean ρ X - traceMean σ X) *
        (traceMean ρ Y - traceMean σ Y) := by
  dsimp only
  rw [trace_pair_center_state _ _ _ hm (state_mix_trace_one ρ σ htρ htσ t),
    trace_pair_center_state _ _ _ hρ htρ, trace_pair_center_state _ _ _ hσ htσ]
  simp only [← trace_pair_one_left, trace_pair_state_mix]
  exact covariance_mix_identity t _ _ _ _ _ _

end
end Nightfall.GEv6.FullRank
