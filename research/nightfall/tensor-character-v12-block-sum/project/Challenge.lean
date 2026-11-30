import BlockBound
import Bounds
import CubeModels

namespace Nightfall.TensorCharacterV12.ActualBlockSum
open Finset
open Nightfall.TensorCharacterV12.Wave3
open Nightfall.TensorCharacterV12.Wave6
set_option maxHeartbeats 15000000
def replaceBlock {B X : Type*} [DecidableEq B] (x : B → X) (b : B) (y : X) :
    B → X := fun j => if j = b then y else x j

noncomputable def signedReplacement {A B X : Type*} [Fintype B] [DecidableEq B]
    [Fintype X] (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ) : ℝ :=
  ∑ b, ∑ y, v b y * blockValue terms active c f (replaceBlock x b y)

noncomputable def cubeTerms {I : Type*} [Fintype I] [DecidableEq I] (h : ℕ) :
    Finset (Finset I) := univ.filter (fun S => S.card ≤ h)

noncomputable def cubeFactor {I B : Type*} [DecidableEq B] (block : I → B)
    (S : Finset I) (b : B) (z : I → Bool) : ℝ :=
  ∏ i ∈ S.filter (fun i => block i = b), sign (z i)

theorem replacement_product {B X : Type*} [DecidableEq B]
    (S : Finset B) (f : B → X → ℝ) (x : B → X) (b : B) (y : X) :
    (∏ j ∈ S, f j (replaceBlock x b y j)) =
      if b ∈ S then f b y * ∏ j ∈ S.erase b, f j (x j)
      else ∏ j ∈ S, f j (x j) := by sorry

theorem signed_replacement_expansion {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ)
    (hz : ∀ b, ∑ y,v b y = 0) :
    signedReplacement terms active c f x v =
      ∑ a ∈ terms, c a * ∑ b ∈ active a,
        (∑ y,v b y*f a b y) * ∏ j ∈ (active a).erase b, f a j (x j) := by sorry

theorem stochastic_replacement_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M : ℝ) (d : ℕ)
    (hM : 0 < M) (hd : ∀ a ∈ terms,(active a).card ≤ d)
    (hT : ∀ b y,0 ≤ T b y) (h1 : ∀ b,∑ y,T b y = 1)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x
      (fun b y => T b y - if y = x b then 1 else 0)| ≤ 2*(d:ℝ)^2*M := by sorry

theorem signed_block_sum_pos {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Nonempty X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ) (a M : ℝ) (d : ℕ)
    (ha : 0 < a) (hM : 0 < M) (hd : ∀ u ∈ terms,(active u).card ≤ d)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x v| ≤ 2*(d:ℝ)^2*a*M := by sorry

theorem signed_block_sum {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Nonempty X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ) (a M : ℝ) (d : ℕ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hd : ∀ u ∈ terms,(active u).card ≤ d)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x v| ≤ 2*(d:ℝ)^2*a*M := by sorry

theorem cube_block_monomial {I B : Type*} [DecidableEq B]
    (block : I → B) (S : Finset I) (z : B → I → Bool) :
    (∏ b ∈ S.image block, cubeFactor block S b (z b)) =
      ∏ i ∈ S, sign (z (block i) i) := by sorry

theorem cube_block_value {I B : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq B] (block : I → B) (p : Coeff I) (h : ℕ)
    (hp : Degree p h) (z : B → I → Bool) :
    blockValue (cubeTerms h) (fun S => S.image block) p (cubeFactor block) z =
      ambientEval (fun i => z (block i) i) p := by sorry

theorem actual_cube_block_bound {I B : Type*}
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (block : I → B) (p : Coeff I) (h : ℕ) (hp : Degree p h)
    (x : I → Bool) (v : B → (I → Bool) → ℝ) (a M : ℝ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hbound : Bounded p M)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a) :
    |∑ b,∑ y,v b y * ambientEval (fun i => if block i = b then y i else x i) p|
      ≤ 2*(h:ℝ)^2*a*M := by sorry

end Nightfall.TensorCharacterV12.ActualBlockSum
