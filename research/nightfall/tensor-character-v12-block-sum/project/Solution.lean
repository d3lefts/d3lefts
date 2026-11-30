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
      else ∏ j ∈ S, f j (x j) := by
  classical
  by_cases hb : b ∈ S
  · rw [if_pos hb]
    calc
      _ = ∏ j ∈ insert b (S.erase b), f j (replaceBlock x b y j) := by
        rw [Finset.insert_erase hb]
      _ = f b y * ∏ j ∈ S.erase b, f j (replaceBlock x b y j) := by
        rw [Finset.prod_insert (by simp)]
        simp [replaceBlock]
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [replaceBlock,(Finset.mem_erase.mp hj).1]
  · rw [if_neg hb]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ b := fun h => hb (h ▸ hj)
    simp [replaceBlock,hne]

theorem signed_replacement_expansion {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ)
    (hz : ∀ b, ∑ y,v b y = 0) :
    signedReplacement terms active c f x v =
      ∑ a ∈ terms, c a * ∑ b ∈ active a,
        (∑ y,v b y*f a b y) * ∏ j ∈ (active a).erase b, f a j (x j) := by
  classical
  have hterm (a : A) (b : B) :
      (∑ y, v b y * ∏ j ∈ active a, f a j (replaceBlock x b y j)) =
        if b ∈ active a then (∑ y,v b y*f a b y) *
          ∏ j ∈ (active a).erase b, f a j (x j) else 0 := by
    simp_rw [replacement_product]
    by_cases hb : b ∈ active a
    · simp only [if_pos hb]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp only [if_neg hb]
      rw [← Finset.sum_mul,hz b,zero_mul]
  unfold signedReplacement blockValue
  calc
    _ = ∑ b : B, ∑ y : X, ∑ a ∈ terms,
        c a * (v b y * ∏ j ∈ active a,f a j (replaceBlock x b y j)) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ b : B, ∑ a ∈ terms, ∑ y : X,
        c a * (v b y * ∏ j ∈ active a,f a j (replaceBlock x b y j)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ a ∈ terms,c a * ∑ b : B, ∑ y : X,
        v b y * ∏ j ∈ active a,f a j (replaceBlock x b y j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp

theorem stochastic_replacement_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M : ℝ) (d : ℕ)
    (hM : 0 < M) (hd : ∀ a ∈ terms,(active a).card ≤ d)
    (hT : ∀ b y,0 ≤ T b y) (h1 : ∀ b,∑ y,T b y = 1)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x
      (fun b y => T b y - if y = x b then 1 else 0)| ≤ 2*(d:ℝ)^2*M := by
  classical
  let v : B → X → ℝ := fun b y => T b y - if y = x b then 1 else 0
  have hz (b : B) : ∑ y,v b y = 0 := by
    simp [v,Finset.sum_sub_distrib,h1 b]
  have hm (a : A) (b : B) :
      (∑ y,v b y*f a b y) = (∑ y,T b y*f a b y)-f a b (x b) := by
    simp only [v,sub_mul,Finset.sum_sub_distrib]
    have hdlt : (∑ y : X,(if y = x b then (1:ℝ) else 0)*f a b y) =
        f a b (x b) := by
      rw [Finset.sum_eq_single (x b)]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hdlt]
  change |signedReplacement terms active c f x v| ≤ _
  rw [signed_replacement_expansion terms active c f x v hz]
  simp_rw [hm]
  exact stochastic_derivative_bound terms active c f x T M d hM hd hT h1 hbound

theorem signed_block_sum_pos {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Nonempty X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ) (a M : ℝ) (d : ℕ)
    (ha : 0 < a) (hM : 0 < M) (hd : ∀ u ∈ terms,(active u).card ≤ d)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x v| ≤ 2*(d:ℝ)^2*a*M := by
  classical
  have hs (b : B) := Nightfall.TensorCharacterV12.stochastic_row_split
    (v b) a ha (hz b) (hnorm b)
  choose p n hp hn hp1 hn1 he using hs
  let vp : B → X → ℝ := fun b y => p b y - if y = x b then 1 else 0
  let vn : B → X → ℝ := fun b y => n b y - if y = x b then 1 else 0
  have hpD := stochastic_replacement_bound terms active c f x p M d hM hd hp hp1 hbound
  have hnD := stochastic_replacement_bound terms active c f x n M d hM hd hn hn1 hbound
  have hlin : signedReplacement terms active c f x v =
      (a/2)*(signedReplacement terms active c f x vp -
        signedReplacement terms active c f x vn) := by
    unfold signedReplacement
    have hpoint (b : B) (y : X) :
        v b y * blockValue terms active c f (replaceBlock x b y) =
        (a/2)*(vp b y * blockValue terms active c f (replaceBlock x b y) -
          vn b y * blockValue terms active c f (replaceBlock x b y)) := by
      rw [he b y]
      dsimp [vp,vn]
      ring
    simp_rw [hpoint,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hlin]
  exact signed_block_bound a M d _ _ ha.le hpD hnD

theorem signed_block_sum {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Nonempty X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (v : B → X → ℝ) (a M : ℝ) (d : ℕ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hd : ∀ u ∈ terms,(active u).card ≤ d)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |signedReplacement terms active c f x v| ≤ 2*(d:ℝ)^2*a*M := by
  classical
  by_cases ha0 : a = 0
  · have hv (b : B) (y : X) : v b y = 0 := by
      have hh : |v b y| ≤ ∑ z,|v b z| :=
        Finset.single_le_sum (fun z _ => abs_nonneg (v b z)) (Finset.mem_univ y)
      have h0 : |v b y| ≤ 0 := by simpa [ha0] using hh.trans (hnorm b)
      exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    simp [signedReplacement,hv,ha0]
  by_cases hM0 : M = 0
  · have hv (z : B → X) : blockValue terms active c f z = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa [hM0] using hbound z) (abs_nonneg _))
    simp [signedReplacement,hv,hM0]
  exact signed_block_sum_pos terms active c f x v a M d
    (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hM (Ne.symm hM0))
    hd hz hnorm hbound

theorem cube_block_monomial {I B : Type*} [DecidableEq B]
    (block : I → B) (S : Finset I) (z : B → I → Bool) :
    (∏ b ∈ S.image block, cubeFactor block S b (z b)) =
      ∏ i ∈ S, sign (z (block i) i) := by
  classical
  unfold cubeFactor
  calc
    _ = ∏ b ∈ S.image block, ∏ i ∈ S.filter (fun i => block i = b),
        sign (z (block i) i) := by
      apply Finset.prod_congr rfl
      intro b _
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.prod_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) _

theorem cube_block_value {I B : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq B] (block : I → B) (p : Coeff I) (h : ℕ)
    (hp : Degree p h) (z : B → I → Bool) :
    blockValue (cubeTerms h) (fun S => S.image block) p (cubeFactor block) z =
      ambientEval (fun i => z (block i) i) p := by
  classical
  unfold blockValue
  simp_rw [cube_block_monomial]
  change (∑ S ∈ cubeTerms h,p S * ∏ i ∈ S,sign (z (block i) i)) =
    ∑ S : Finset I,p S * ∏ i ∈ S,sign (z (block i) i)
  apply Finset.sum_subset (Finset.subset_univ _)
  intro S _ hn
  have hc : h < S.card := by
    by_contra! hh
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  rw [hp S hc,zero_mul]

theorem actual_cube_block_bound {I B : Type*}
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (block : I → B) (p : Coeff I) (h : ℕ) (hp : Degree p h)
    (x : I → Bool) (v : B → (I → Bool) → ℝ) (a M : ℝ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hbound : Bounded p M)
    (hz : ∀ b,∑ y,v b y = 0) (hnorm : ∀ b,∑ y,|v b y| ≤ a) :
    |∑ b,∑ y,v b y * ambientEval (fun i => if block i = b then y i else x i) p|
      ≤ 2*(h:ℝ)^2*a*M := by
  classical
  have hdeg : ∀ S ∈ (cubeTerms h : Finset (Finset I)), (S.image block).card ≤ h := by
    intro S hS
    exact Finset.card_image_le.trans (Finset.mem_filter.mp hS).2
  have hbound' : ∀ z : B → I → Bool,
      |blockValue (cubeTerms h) (fun S => S.image block) p (cubeFactor block) z| ≤ M := by
    intro z
    rw [cube_block_value block p h hp]
    exact hbound _
  have h' := signed_block_sum (cubeTerms h) (fun S => S.image block) p
    (cubeFactor block) (fun _ => x) v a M h ha hM hdeg hz hnorm hbound'
  unfold signedReplacement at h'
  simp_rw [cube_block_value block p h hp] at h'
  calc
    |∑ b, ∑ y, v b y * ambientEval (fun i => if block i = b then y i else x i) p| =
        |∑ b, ∑ y, v b y * ambientEval (fun i => replaceBlock (fun _ => x) b y (block i) i) p| := by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      congr 1
      congr 1
      funext i
      by_cases he : block i = b <;> simp [replaceBlock,he]
    _ ≤ _ := h'

end Nightfall.TensorCharacterV12.ActualBlockSum
