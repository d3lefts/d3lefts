import GESlowLeakHeatBathSource

namespace Nightfall.GEv6.HeatBath
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def sourceMean (p : (I → Bool) → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x,p x*f x

def sourceVariance (p : (I → Bool) → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x,p x*(f x-sourceMean p f)^2

def RootHeatBathGap (p : (I → Bool) → ℝ) (γ : ℝ) : Prop :=
  ∀ f, γ*sourceVariance p f ≤ ∑ i,nativeInfluence p i f

/-- The squared section slope controls the native influence of that
coordinate, even though the input law need not be independent. -/
theorem native_influence_le_section_slope (p : (I → Bool) → ℝ)
    (hp : ∀ x,0<p x) (i : I) (f : (I → Bool) → ℝ) (g : Frozen i → ℝ)
    (hg : ∀ z, f (fill i z true)-f (fill i z false)=2*g z) :
    nativeInfluence p i f ≤ sourceMean p (fun x => (g (freeze i x))^2) := by
  rw [heatbath_native_influence_of_gradient p hp i f g hg]
  unfold sourceMean
  rw [sum_original_binary_fibers i]
  apply sum_le_sum
  intro z _
  simp only [freeze_fill]
  have hs : 0 ≤ sectionWeight p i z := add_nonneg (hp _).le (hp _).le
  have hv : condVarSpin p i z ≤ 1 := by
    unfold condVarSpin
    linarith [sq_nonneg (conditionalSpin p i z)]
  calc
    _ ≤ sectionWeight p i z*1*(g z)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hs) (sq_nonneg _)
    _ = _ := by unfold sectionWeight; ring

theorem source_mean_section_const (p : (I → Bool) → ℝ)
    (hp1 : ∑ x,p x=1) (i : I) (a : ℝ) :
    sourceMean p (fun x => ((fun _ : Frozen i => a) (freeze i x))^2) = a^2 := by
  unfold sourceMean
  change (∑ x, p x * a^2) = a^2
  rw [← Finset.sum_mul,hp1,one_mul]

/-- The root gap yields an upper covariance bound for every linear form.
No response or posterior bound enters the argument. -/
theorem root_gap_linear_variance (p : (I → Bool) → ℝ)
    (hp : ∀ x,0<p x) (hp1 : ∑ x,p x=1) (γ : ℝ) (hγ : 0<γ)
    (hgap : RootHeatBathGap p γ) (a m : I → ℝ) :
    sourceVariance p (fun x => ∑ i,a i*(spin (x i)-m i))
      ≤ (∑ i,(a i)^2)/γ := by
  let f := fun (x : I → Bool) => ∑ i,a i*(spin (x i)-m i)
  have hb (i : I) : nativeInfluence p i f ≤ (a i)^2 := by
    have hdiff (z : Frozen i) : f (fill i z true)-f (fill i z false)=2*a i := by
      unfold f
      rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
      · simp [spin] <;> ring
      · intro j _ hj
        simp [fill,Function.update_of_ne hj]
      · intro h
        exact (h (mem_univ i)).elim
    have h := native_influence_le_section_slope p hp i f (fun _ => a i) hdiff
    rw [source_mean_section_const p hp1 i (a i)] at h
    exact h
  apply (le_div_iff₀ hγ).2
  rw [mul_comm]
  exact (hgap f).trans (sum_le_sum fun i _ => hb i)

end
end Nightfall.GEv6.HeatBath
