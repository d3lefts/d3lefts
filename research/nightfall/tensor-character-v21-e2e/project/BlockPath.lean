import Wave3Models

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem affine_degree (u v : ℝ) : (affine u v).natDegree ≤ 1 := by
  unfold affine
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    (by simpa using (Polynomial.natDegree_mul_le (p := (X : Polynomial ℝ)) (q := C (v-u)))))

theorem blockPath_degree {A B : Type*} [DecidableEq B]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (u v : A → B → ℝ) (h : ℕ) (hs : ∀ a ∈ terms, (active a).card ≤ h) :
    (blockPath terms active c u v).natDegree ≤ h := by
  classical
  have hp : ∀ a (S : Finset B), (∏ b ∈ S, affine (u a b) (v a b)).natDegree ≤ S.card := by
    intro a S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih =>
      rw [Finset.prod_insert hb,Finset.card_insert_of_notMem hb]
      exact Polynomial.natDegree_mul_le.trans (by have h1 := affine_degree (u a b) (v a b); omega)
  unfold blockPath
  induction terms using Finset.induction_on with
  | empty => simp
  | @insert a terms ha ih =>
    rw [Finset.sum_insert ha]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((hp a (active a)).trans (hs a (Finset.mem_insert_self _ _)))
    · exact ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem blockPath_derivative {A B : Type*} [DecidableEq B]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (u v : A → B → ℝ) :
    (Polynomial.derivative (blockPath terms active c u v)).eval 0 =
      ∑ a ∈ terms, c a * ∑ b ∈ active a, (v a b-u a b) *
        ∏ j ∈ (active a).erase b, u a j := by
  classical
  unfold blockPath
  rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp [affine, Polynomial.eval_prod, Polynomial.derivative_mul, mul_comm]

theorem blockPath_eval {A B : Type*} (terms : Finset A)
    (active : A → Finset B) (c : A → ℝ) (u v : A → B → ℝ) (t : ℝ) :
    (blockPath terms active c u v).eval t =
      ∑ a ∈ terms, c a * ∏ b ∈ active a, ((1-t)*u a b+t*v a b) := by
  classical
  unfold blockPath
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  simp [affine]
  ring

theorem product_expectation {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X]
    (S : Finset B) (p f : B → X → ℝ) (hp : ∀ b, ∑ y, p b y = 1) :
    (∑ z : B → X, (∏ b, p b (z b))*(∏ b ∈ S, f b (z b))) =
      ∏ b ∈ S, ∑ y, p b y*f b y := by
  classical
  let F : B → X → ℝ := fun b y => if b ∈ S then f b y else 1
  have h1 (z : B → X) : (∏ b ∈ S, f b (z b)) = ∏ b, F b (z b) := by
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ S)
    · intro b hb; simp [F, (Finset.mem_sdiff.mp hb).2]
    · intro b hb; simp [F,hb]
  simp_rw [h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun b y => p b y * F b y)]
  symm
  apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ S)
  · intro b hb
    simp [F,(Finset.mem_sdiff.mp hb).2,hp b]
  · intro b hb
    apply Finset.sum_congr rfl
    intro y _
    simp [F,hb]

theorem stochastic_path_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M t : ℝ)
    (hT : ∀ b y, 0 ≤ T b y) (h1 : ∀ b, ∑ y,T b y = 1)
    (h0 : 0 ≤ t) (ht : t ≤ 1)
    (hbound : ∀ z, |blockValue terms active c f z| ≤ M) :
    |(blockPath terms active c (fun a b => f a b (x b))
      (fun a b => ∑ y,T b y*f a b y)).eval t| ≤ M := by
  classical
  let p := mix T x t
  have hp0 : ∀ b y, 0 ≤ p b y := by
    intro b y
    unfold p mix
    apply add_nonneg
    · exact mul_nonneg (sub_nonneg.mpr ht) (by split <;> positivity)
    · exact mul_nonneg h0 (hT b y)
  have hp1 : ∀ b, ∑ y,p b y = 1 := by
    intro b
    simp only [p,mix,Finset.sum_add_distrib,← Finset.mul_sum,h1 b]
    simp
  have hfactor (a : A) (b : B) : (∑ y,p b y*f a b y) =
      (1-t)*f a b (x b)+t*(∑ y,T b y*f a b y) := by
    simp only [p,mix,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    have hh : (∑ y : X, (if y = x b then (1:ℝ) else 0)*f a b y) = f a b (x b) := by
      rw [Finset.sum_eq_single (x b)]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hh]
  let w : (B → X) → ℝ := fun z => ∏ b,p b (z b)
  have hw0 : ∀ z,0 ≤ w z := fun z => Finset.prod_nonneg (fun b _ => hp0 b (z b))
  have hw1 : ∑ z,w z = 1 := by
    unfold w
    rw [← Fintype.prod_sum]
    simp [hp1]
  have heq : (blockPath terms active c (fun a b => f a b (x b))
      (fun a b => ∑ y,T b y*f a b y)).eval t =
        ∑ z,w z*blockValue terms active c f z := by
    rw [blockPath_eval]
    unfold blockValue
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [show ∀ z, w z*(c a*∏ b ∈ active a,f a b (z b)) =
        c a*(w z*∏ b ∈ active a,f a b (z b)) from fun z => by ring]
    rw [← Finset.mul_sum, show (∑ z,w z*∏ b ∈ active a,f a b (z b)) =
        ∏ b ∈ active a,∑ y,p b y*f a b y from product_expectation (active a) p (f a) hp1]
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    simpa only [Finset.mul_sum] using (hfactor a b).symm
  rw [heq]
  calc
    _ ≤ ∑ z, |w z*blockValue terms active c f z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z,w z*|blockValue terms active c f z| := by
      apply Finset.sum_congr rfl
      intro z _; rw [abs_mul,abs_of_nonneg (hw0 z)]
    _ ≤ ∑ z,w z*M := Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hbound z) (hw0 z))
    _ = M := by rw [← Finset.sum_mul,hw1,one_mul]

end Nightfall.TensorCharacterV12.Wave3
