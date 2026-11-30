import BlockPath
import Markov

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem stochastic_derivative_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M : ℝ) (d : ℕ)
    (hM : 0 < M) (hd : ∀ a ∈ terms,(active a).card ≤ d)
    (hT : ∀ b y,0 ≤ T b y) (h1 : ∀ b,∑ y,T b y = 1)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |∑ a ∈ terms, c a * ∑ b ∈ active a,
      ((∑ y,T b y*f a b y)-f a b (x b)) *
      ∏ j ∈ (active a).erase b,f a j (x j)| ≤ 2*(d:ℝ)^2*M := by
  classical
  let u : A → B → ℝ := fun a b => f a b (x b)
  let v : A → B → ℝ := fun a b => ∑ y,T b y*f a b y
  have h := markov_zero (blockPath terms active c u v) d M hM
    (blockPath_degree terms active c u v d hd)
    (fun t ht => stochastic_path_bound terms active c f x T M t hT h1 ht.1 ht.2 hbound)
  rw [blockPath_derivative] at h
  exact h

theorem signed_block_bound (a M : ℝ) (d : ℕ) (p n : ℝ)
    (ha : 0 ≤ a) (hp : |p| ≤ 2*(d:ℝ)^2*M)
    (hn : |n| ≤ 2*(d:ℝ)^2*M) :
    |(a/2)*(p-n)| ≤ 2*(d:ℝ)^2*a*M := by
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a/2)]
  have h := abs_sub_le p 0 n
  have h' : |p-n| ≤ 4*(d:ℝ)^2*M := by
    simp [abs_neg] at h
    linarith
  calc
    _ ≤ (a/2)*(4*(d:ℝ)^2*M) := mul_le_mul_of_nonneg_left h' (by linarith)
    _ = _ := by ring

end Nightfall.TensorCharacterV12.Wave3
