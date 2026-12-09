import GESlowLeakExactShadowRule

namespace Nightfall.GEv6
open Finset Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- The actual bounded scalar risk transfer. A projection certificate
matches the signed perturbation on each low-order test and has zero mean.
The sharp factor one half uses a bounded squared loss, not merely its norm. -/
theorem spectral_shadow_tree_risk
    (p q D : (I → A) → ℝ) (d n : ℕ)
    (h0 : ∀ x,0 ≤ q x) (h1 : ∑ x,q x=1) (hz : ∑ x,q x*D x=0)
    (hm : LocalMomentAgreement p (fun x => q x*(1+D x)) (max (2*d) (d+n)))
    (f : (I → A) → ℝ) (hf : ∀ x,0 ≤ f x ∧ f x≤1) (hdeg : HasProdDegreeLE f d)
    (r : ReadTree I A) (hr : Fits n r)
    (hb : ∀ x : I → A,0 ≤ evalRead (fun i x => x i) x r ∧ evalRead (fun i x => x i) x r ≤ 1) :
    |treeLoss (fun i x => x i) f p r - treeLoss (fun i x => x i) f q r| ≤
      Real.sqrt (∑ x,q x*(D x)^2)/2 := by
  let g := fun x : I → A => (f x-evalRead (fun i x => x i) x r)^2
  have hG (x : I → A) : 0 ≤ g x ∧ g x ≤ 1 := by
    have hp := hf x
    have ht := hb x
    have e (z : ℝ) (h : |z| ≤ 1) : z^2 ≤ 1 :=
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) h 2)
    refine ⟨sq_nonneg _,e _ (abs_le.mpr ?_)⟩
    constructor <;> linarith [hp.1,hp.2,ht.1,ht.2]
  have hl := exact_shadow_tree_mse p (fun x => q x*(1+D x)) d n hm f hdeg r hr
  rw [treeLoss_eq_original_mse,treeLoss_eq_original_mse,hl]
  change |(∑ x,q x*(1+D x)*g x)-(∑ x,q x*g x)| ≤ _
  have he : (∑ x,q x*(1+D x)*g x)-(∑ x,q x*g x) =
      ∑ x,q x*D x*(g x-1/2) := by
    have he1 : (∑ x,q x*(1+D x)*g x) =
        (∑ x,q x*g x)+(∑ x,q x*D x*g x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [he1,add_sub_cancel_left]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero]
  rw [he]
  let U := fun x => q x*(D x)^2
  let V := fun x => q x*(g x-1/2)^2
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (univ : Finset (I → A)))
    (fun x _ => mul_nonneg (h0 x) (sq_nonneg (D x)))
    (fun x _ => mul_nonneg (h0 x) (sq_nonneg (g x-1/2)))
    (fun x _ => le_of_eq (show (q x*D x*(g x-1/2))^2=U x*V x by dsimp [U,V]; ring))
  have hV : ∑ x,V x ≤ 1/4 := by
    calc
      _ ≤ ∑ x,q x*(1/4) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (show (g x-1/2)^2 ≤ 1/4 by
          nlinarith [mul_nonneg (hG x).1 (sub_nonneg.mpr (hG x).2)]) (h0 x)
      _ = _ := by rw [← Finset.sum_mul,h1,one_mul]
  have hU : 0 ≤ ∑ x,U x := Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (sq_nonneg _)
  have hs : (∑ x,q x*D x*(g x-1/2))^2 ≤ (∑ x,U x)/4 := by
    exact hh.trans ((mul_le_mul_of_nonneg_left hV hU).trans_eq (by ring))
  refine (le_of_eq (Real.sqrt_sq_eq_abs _).symm).trans ?_
  have hh' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_div hU] at hh'
  norm_num at hh'
  exact hh'

end
end Nightfall.GEv6
