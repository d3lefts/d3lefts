import GESlowLeakObservationCost

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X I L : Type} [Fintype X] [Add L]

/-- Every leaf value is clipped to the target range. -/
def spectralBoundedLeaves {I : Type} : ReadTree I Bool → Prop
  | .stop z => 0 ≤ z ∧ z≤1
  | .read _ next => ∀ b,spectralBoundedLeaves (next b)

/-- Multiplying by a character translates its label. A Boolean parity read
splits a correlation into four half-weighted child correlations. -/
theorem parity_tree_centered_correlation (obs : I → X → Bool)
    (χ : L → X → ℝ) (label : I → L)
    (hread : ∀ i x, χ (label i) x = if obs i x then 1 else -1)
    (hmul : ∀ u i x, χ u x * χ (label i) x = χ (u+label i) x)
    (a : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcoef : ∀ u, |∑ x,a x*χ u x| ≤ B) (r : ReadTree I Bool) :
    ∀ n, Fits n r →
      spectralBoundedLeaves r →
      ∀ u, |∑ x,a x*χ u x*evalRead obs x r| ≤ 2^n*B := by
  induction r with
  | stop z =>
    intro n _ hz u
    change 0 ≤ z ∧ z ≤ 1 at hz
    change |∑ x,a x*χ u x*z| ≤ _
    rw [← Finset.sum_mul,abs_mul,abs_of_nonneg hz.1]
    have hn : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right (hcoef u) hz.1,
      mul_le_mul_of_nonneg_left hz.2 hB,mul_le_mul_of_nonneg_right hn hB]
  | read i next ih =>
    intro n hn hb u
    cases n with
    | zero => exact False.elim hn
    | succ k =>
      let C := fun b v => ∑ x,a x*χ v x*evalRead obs x (next b)
      have hC (b : Bool) (v : L) : |C b v| ≤ 2^k*B := ih b k (hn b) (hb b) v
      have hsplit : (∑ x,a x*χ u x*evalRead obs x (.read i next)) =
          (C true u+C true (u+label i)+C false u-C false (u+label i))/2 := by
        unfold C
        rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        rw [← hmul,hread]
        cases hh : obs i x <;> simp only [evalRead,hh,if_true,if_false] <;> ring
      rw [hsplit,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),div_le_iff₀ (by norm_num)]
      have h1 := abs_add_le (C true u) (C true (u+label i))
      have h2 := abs_add_le (C true u+C true (u+label i)) (C false u)
      have h3 := abs_add_le (C true u+C true (u+label i)+C false u) (-C false (u+label i))
      rw [abs_neg,← sub_eq_add_neg] at h3
      rw [pow_succ]
      linarith [hC true u,hC true (u+label i),hC false u,hC false (u+label i)]


/-- Lemma S's Fourier obstruction with actual squared error and depth.
Specialize the characters to the uniform parity source. The zeroth
coefficient vanishes after centering, so B can be the maximum over nonzero
labels, including the degenerate B=0 case without division. -/
theorem parity_tree_spectral_variance_bound [Zero L] (obs : I → X → Bool)
    (χ : L → X → ℝ) (label : I → L)
    (hχ0 : ∀ x,χ 0 x=1)
    (hread : ∀ i x,χ (label i) x = if obs i x then 1 else -1)
    (hmul : ∀ u i x,χ u x*χ (label i) x=χ (u+label i) x)
    (p f : X → ℝ) (hp0 : ∀ x,0≤p x) (hp : ∑ x,p x=1)
    (n : ℕ) (B τ : ℝ) (hB : 0≤B)
    (hF : ∀ u, |∑ x,p x*(f x-∑ y,p y*f y)*χ u x| ≤ B)
    (r : ReadTree I Bool) (hr : Fits n r) (hb : spectralBoundedLeaves r)
    (herr : (∑ x,p x*(f x-evalRead obs x r)^2) ≤ τ) :
    (∑ x,p x*(f x-∑ y,p y*f y)^2)-τ ≤ 2*(2:ℝ)^n*B := by
  let μ := ∑ x,p x*f x
  let g := fun x => evalRead obs x r
  have hc := parity_tree_centered_correlation obs χ label hread hmul
    (fun x => p x*(f x-μ)) B hB hF r n hr hb 0
  simp only [hχ0,mul_one] at hc
  have hcenter : ∑ x,p x*(f x-μ)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul,μ,sub_self]
  have hsq (x : X) : p x*(f x-g x)^2 =
      p x*(f x-μ)^2 + p x*(g x-μ)^2 -
      2*(p x*(f x-μ)*g x) + (2*μ)*(p x*(f x-μ)) := by ring
  have he : (∑ x,p x*(f x-g x)^2) =
      (∑ x,p x*(f x-μ)^2)+(∑ x,p x*(g x-μ)^2)-
        2*(∑ x,p x*(f x-μ)*g x) := by
    simp only [hsq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hcenter,mul_zero,add_zero]
  have hnon : 0≤∑ x,p x*(g x-μ)^2 := sum_nonneg fun x _ => mul_nonneg (hp0 x) (sq_nonneg _)
  have hlinear := (le_abs_self (∑ x,p x*(f x-μ)*g x)).trans hc
  change (∑ x,p x*(f x-g x)^2) ≤ τ at herr
  change (∑ x,p x*(f x-μ)^2)-τ ≤ 2*(2:ℝ)^n*B
  linarith
end
end Nightfall.GEv6
