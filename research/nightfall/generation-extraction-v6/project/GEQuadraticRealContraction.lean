import GEQuadraticBilinearBridge

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def signedAmplitude (d : I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  Real.sqrt (d i) * x i

def normalizedQuadratic (d : I → ℝ) (M : Matrix I I ℝ) : Matrix I I ℝ :=
  fun i j => M i j / (Real.sqrt (d i) * Real.sqrt (d j))

theorem normalized_quadratic_eval
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (M : Matrix I I ℝ) (v w : I → ℝ) :
    qbilin (normalizedQuadratic d M) v w =
      qbilin M (fun i => v i / Real.sqrt (d i)) (fun i => w i / Real.sqrt (d i)) := by
  unfold qbilin normalizedQuadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hi := (Real.sqrt_pos.2 (hd i)).ne'
  have hj := (Real.sqrt_pos.2 (hd j)).ne'
  field_simp <;> ring

/-- A strictly positive dominating diagonal of unit trace turns a bounded
real quadratic form into a symmetric contraction on the actual query
amplitudes. This is the congruence step, not an SDP existence claim. -/
theorem diagonal_domination_real_query
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (hd1 : ∑ i,d i=1)
    (M : Matrix I I ℝ) (hM : ∀ i j, M i j=M j i)
    (hdom : ∀ y : I → ℝ, |qbilin M y y| ≤ ∑ i,d i*(y i)^2)
    (x : I → ℝ) (hx : ∀ i,(x i)^2=1) :
    let W := normalizedQuadratic d M
    let ψ := signedAmplitude d x
    (∀ i j, W i j=W j i) ∧
      (∀ v : I → ℝ, |qbilin W v v| ≤ ∑ i,(v i)^2) ∧
      (∑ i,(ψ i)^2)=1 ∧ qbilin W ψ ψ=qbilin M x x := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold normalizedQuadratic
    rw [hM i j,mul_comm (Real.sqrt (d i))]
  · intro v
    rw [normalized_quadratic_eval d hd]
    refine (hdom _).trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    rw [div_pow, Real.sq_sqrt (hd i).le]
    field_simp [(hd i).ne']
  · calc
      (∑ i,(signedAmplitude d x i)^2) = ∑ i,d i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [signedAmplitude,mul_pow,Real.sq_sqrt (hd i).le,hx i,mul_one]
      _ = 1 := hd1
  · rw [normalized_quadratic_eval d hd]
    have he : (fun i => signedAmplitude d x i / Real.sqrt (d i)) = x := by
      funext i
      unfold signedAmplitude
      rw [mul_comm]
      exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (hd i)).ne'
    rw [he]

end
end Nightfall.GEv6.QuadraticTransfer
