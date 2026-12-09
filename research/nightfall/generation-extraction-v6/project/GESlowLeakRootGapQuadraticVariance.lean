import GESlowLeakRootGapLinearVariance

namespace Nightfall.GEv6.HeatBath
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def sourceCenteredSpin (p : (I → Bool) → ℝ) (x : I → Bool) (i : I) : ℝ :=
  spin (x i) - sourceMean p (fun y => spin (y i))

def sourceLinear (p : (I → Bool) → ℝ) (a : I → ℝ) (x : I → Bool) : ℝ :=
  ∑ i, a i * sourceCenteredSpin p x i

theorem source_centered_spin_mean (p : (I → Bool) → ℝ)
    (hp1 : ∑ x,p x=1) (i : I) :
    (∑ x,p x*sourceCenteredSpin p x i)=0 := by
  unfold sourceCenteredSpin
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp1,one_mul]
  simp [sourceMean]

theorem source_linear_mean (p : (I → Bool) → ℝ)
    (hp1 : ∑ x,p x=1) (a : I → ℝ) : sourceMean p (sourceLinear p a)=0 := by
  unfold sourceMean sourceLinear
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = a i * (∑ x,p x * sourceCenteredSpin p x i) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [source_centered_spin_mean p hp1 i,mul_zero]

theorem source_linear_second_moment (p : (I → Bool) → ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1) (γ : ℝ) (hγ : 0<γ)
    (hgap : RootHeatBathGap p γ) (a : I → ℝ) :
    sourceMean p (fun x => (sourceLinear p a x)^2) ≤ (∑ i,(a i)^2)/γ := by
  have hv := root_gap_linear_variance p hp hp1 γ hγ hgap a
    (fun i => sourceMean p (fun y => spin (y i)))
  change sourceVariance p (sourceLinear p a) ≤ _ at hv
  unfold sourceVariance at hv
  rw [source_linear_mean p hp1 a] at hv
  simpa only [sourceMean,sub_zero] using hv

theorem source_affine_second_moment (p : (I → Bool) → ℝ)
    (hp1 : ∑ x,p x=1) (a : I → ℝ) (d : ℝ) :
    sourceMean p (fun x => (d+sourceLinear p a x)^2) =
      d^2 + sourceMean p (fun x => (sourceLinear p a x)^2) := by
  have hexp (x : I → Bool) : p x*(d+sourceLinear p a x)^2 =
      p x*d^2+((2*d)*(p x*sourceLinear p a x)+p x*(sourceLinear p a x)^2) := by
    ring
  unfold sourceMean
  simp_rw [hexp,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hp1,one_mul,← Finset.mul_sum]
  change d^2 + (2*d*sourceMean p (sourceLinear p a) + _) = _
  rw [source_linear_mean p hp1 a,mul_zero,zero_add]

/-- Quadratic covariance bound on the original law, for an observable with
the exact affine slope on every original binary section. -/
theorem root_gap_quadratic_variance_of_slopes (p : (I → Bool) → ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1) (γ : ℝ) (hγ : 0<γ)
    (hgap : RootHeatBathGap p γ) (f : (I → Bool) → ℝ)
    (d : I → ℝ) (H : I → I → ℝ) (g : (i : I) → Frozen i → ℝ)
    (hg : ∀ i z, f (fill i z true)-f (fill i z false)=2*g i z)
    (ha : ∀ i x, g i (freeze i x) = d i + sourceLinear p (H i) x) :
    sourceVariance p f ≤ (∑ i,((d i)^2+(∑ j,(H i j)^2)/γ))/γ := by
  apply (le_div_iff₀ hγ).2
  rw [mul_comm]
  refine (hgap f).trans ?_
  apply sum_le_sum
  intro i _
  refine (native_influence_le_section_slope p hp i f (g i) (hg i)).trans ?_
  simp_rw [ha i]
  rw [source_affine_second_moment p hp1 (H i) (d i)]
  exact add_le_add (le_refl _) (source_linear_second_moment p hp hp1 γ hγ hgap (H i))

end
end Nightfall.GEv6.HeatBath
