import MixtureSimulation

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.Mixture
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Influence
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype T]

/-- The conditional mean minimizes weighted squared loss at every
history, including zero-weight histories. -/
theorem mixture_risk_le_constant
    (P : T → I → A → ℝ) (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (w : T → ℝ) (hw : ∀ θ,0 ≤ w θ) (f : (I → A) → ℝ) (c : ℝ) :
    mvar P w f ≤ Ex P w (fun x => (f x-c)^2) := by
  let m := mmean P w f
  have hmass : 0 ≤ Vs w := Finset.sum_nonneg fun θ _ => hw θ
  rcases hmass.eq_or_lt with hm0 | hm0
  · have hzero (θ : T) : w θ = 0 :=
      le_antisymm ((Finset.single_le_sum (fun θ _ => hw θ) (mem_univ θ)).trans_eq hm0.symm) (hw θ)
    simp [mvar,Ex,hzero]
  · have hc : ∑ θ,w θ*(pexp (P θ) f-m) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      change Ex P w f - Vs w*m = 0
      dsimp [m,mmean]
      field_simp [hm0.ne']
      <;> ring
    have hshift : (∑ θ,w θ*(pexp (P θ) f-c)^2) =
        (∑ θ,w θ*(pexp (P θ) f-m)^2) + Vs w*(m-c)^2 := by
      calc
        _ = ∑ θ,(w θ*(pexp (P θ) f-m)^2+
            (2*(m-c))*(w θ*(pexp (P θ) f-m))+w θ*(m-c)^2) :=
          Finset.sum_congr rfl fun θ _ => by ring
        _ = _ := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
            ← Finset.mul_sum,← Finset.sum_mul,hc]
          change _ + 2*(m-c)*0 + Vs w*(m-c)^2 = _
          ring
    have hEx : Ex P w (fun x => (f x-c)^2) =
        (∑ θ,w θ*pvar (P θ) f)+(∑ θ,w θ*(pexp (P θ) f-c)^2) := by
      unfold Ex
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro θ _
      rw [← mul_add]
      apply congrArg (fun y => w θ*y)
      exact sum_sq_shift (P θ) (hP1 θ) f c
    rw [mvar_decomp P hP1,hEx,hshift]
    linarith [mul_nonneg hm0.le (sq_nonneg (m-c))]

/-- The average optimal Bayes risk cannot increase after an actual read.
This is distinct from pointwise monotonicity on child histories. -/
theorem bayes_section_risk_nonincrease
    (P : T → I → A → ℝ) (hP0 : ∀ θ i a,0 ≤ P θ i a)
    (hP1 : ∀ θ i,∑ a,P θ i a=1)
    (w : T → ℝ) (hw : ∀ θ,0 ≤ w θ) (f : (I → A) → ℝ) (j : I) :
    (∑ b,mvar P (upd P w j b) (sect f j b)) ≤ mvar P w f := by
  let c := mmean P w f
  have hH (b : A) (x : I → A) (a : A) :
      (sect f j b (Function.update x j a)-c)^2=(sect f j b x-c)^2 := by
    rw [inv_sect_self f j b x a]
  calc
    _ ≤ ∑ b,Ex P (upd P w j b) (fun x => (sect f j b x-c)^2) :=
      Finset.sum_le_sum fun b _ =>
        mixture_risk_le_constant P hP1 _ (fun θ => mul_nonneg (hw θ) (hP0 θ j b)) _ c
    _ = _ := by
      rw [← Ex_split P hP1 w j (fun b x => (sect f j b x-c)^2) hH]
      have he (x : I → A) : sect f j (x j) x = f x := by simp [sect]
      simp only [he,mvar,c]

end
end Nightfall.GEv6.LatentProjection
