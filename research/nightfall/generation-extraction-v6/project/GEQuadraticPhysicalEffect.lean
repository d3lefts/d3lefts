import GEQuadraticFactorizationMeasurement
import GEOneQueryEffect

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Nightfall.GEv6.OneQuery
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def complexifyEffect (K : Matrix I I ℝ) (i j : I) : ℂ := (K i j : ℂ)

theorem complexify_qform_re (K : Matrix I I ℝ) (z : I → ℂ) :
    (qform (complexifyEffect K) z).re =
    qbilin K (fun i => (z i).re) (fun i => (z i).re) +
      qbilin K (fun i => (z i).im) (fun i => (z i).im) := by
  unfold qform qbilin
  rw [Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [complexifyEffect,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The real binary effect used by the quadratic realization is an
actual complex phase-query effect of the same type used by the coset rules. -/
theorem real_query_effect_is_physical (W : Matrix I I ℝ)
    (hs : ∀ i j,W i j=W j i)
    (hc : ∀ v : I → ℝ, |qbilin W v v| ≤ ∑ i,v i^2) :
    IsEffect (complexifyEffect (realQueryEffect W true)) where
  herm := by
    intro i j
    simp only [complexifyEffect,Complex.star_def,Complex.conj_ofReal,realQueryEffect,if_true]
    by_cases hi : i = j
    · subst j
      rfl
    · simp only [if_neg hi,if_neg (Ne.symm hi),hs j i]
  nonneg := by
    intro z
    rw [complexify_qform_re]
    exact add_nonneg ((real_query_measurement W hc).1 true _) ((real_query_measurement W hc).1 true _)
  le_one := by
    intro z
    rw [complexify_qform_re]
    have h (v : I → ℝ) :
        qbilin (realQueryEffect W true) v v ≤ ∑ i,v i^2 := by
      rw [realQueryEffect_form]
      simp only [if_true]
      linarith [(abs_le.mp (hc v)).2]
    refine (add_le_add (h _) (h _)).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring

theorem real_query_actual_acceptance (w : I → ℝ)
    (W : Matrix I I ℝ) (x : I → ℝ)
    (hw : ∑ i,(signedAmplitude w x i)^2=1) :
    (qform (complexifyEffect (realQueryEffect W true))
      (fun i => (signedAmplitude w x i : ℂ))).re =
      (1+qbilin W (signedAmplitude w x) (signedAmplitude w x))/2 := by
  rw [complexify_qform_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im]
  have hz : qbilin (realQueryEffect W true) (fun _ : I => 0) (fun _ => 0) = 0 := by
    simp [qbilin]
  rw [hz,add_zero,realQueryEffect_form,hw]
  simp

end
end Nightfall.GEv6.QuadraticTransfer
