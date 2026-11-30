import BlockSolution
import BlockRows
import Selector

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV12.Selector
open Nightfall.TensorCharacterV12.ActualBlockSum
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def flipMask (x : I → Bool) (V : Finset I) : I → Bool :=
  fun i => if i ∈ V then !x i else x i

theorem flipMask_insert (x : I → Bool) (V : Finset I) (i : I)
    (hi : i ∉ V) :
    flipMask x (insert i V) = flipMask (flip x i) V := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [flipMask, flip, hi]
  · simp [flipMask, flip, hj]

def selectorFunction (U : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  (∑ V ∈ U.powerset, (-1:ℝ)^V.card * f (flipMask x V)) / (2:ℝ)^U.card

theorem selectorFunction_insert (U : Finset I) (i : I) (hi : i ∉ U)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    selectorFunction (insert i U) f x =
      (selectorFunction U f x - selectorFunction U f (flip x i))/2 := by
  unfold selectorFunction
  rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
  have he :
      (∑ V ∈ U.powerset, (-1:ℝ)^(insert i V).card * f (flipMask x (insert i V))) =
        -(∑ V ∈ U.powerset, (-1:ℝ)^V.card * f (flipMask (flip x i) V)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro V hV
    have hn : i ∉ V := fun h => hi ((Finset.mem_powerset.mp hV) h)
    rw [Finset.card_insert_of_notMem hn,pow_succ,flipMask_insert x V i hn]
    ring
  rw [he]
  ring

theorem selectorFunction_eval (U : Finset I) (p : Coeff I) (x : I → Bool) :
    selectorFunction U (fun y => ambientEval y p) x = ambientEval x (selector U p) := by
  induction U using Finset.induction_on generalizing x with
  | empty =>
    have he : selector ∅ p = p := by funext S; simp [selector]
    simp [selectorFunction,flipMask,he]
  | @insert i U hi ih =>
    rw [selectorFunction_insert U i hi,selector_insert,selector_single_eval,ih,ih]

theorem selectorFunction_bound (U : Finset I) (f : (I → Bool) → ℝ)
    (M : ℝ) (hf : ∀ x, |f x| ≤ M) (x : I → Bool) :
    |selectorFunction U f x| ≤ M := by
  induction U using Finset.induction_on generalizing x with
  | empty => simpa [selectorFunction,flipMask] using hf x
  | @insert i U hi ih =>
    rw [selectorFunction_insert U i hi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht := abs_sub_le (selectorFunction U f x) 0 (selectorFunction U f (flip x i))
    simp only [sub_zero,zero_sub,abs_neg] at ht
    linarith [ih x,ih (flip x i)]

theorem selectorFunction_constant (U : Finset I) (hU : U.Nonempty)
    (x : I → Bool) : selectorFunction U (fun _ => 1) x = 0 := by
  obtain ⟨i,hi⟩ := hU
  rw [← Finset.insert_erase hi,selectorFunction_insert _ _ (by simp)]
  simp [selectorFunction]

theorem selectorFunction_add (U : Finset I) (f g : (I → Bool) → ℝ) (x : I → Bool) :
    selectorFunction U (f+g) x = selectorFunction U f x + selectorFunction U g x := by
  simp [selectorFunction,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]

theorem selectorFunction_scale (U : Finset I) (f : (I → Bool) → ℝ) (r : ℝ)
    (x : I → Bool) :
    selectorFunction U (r • f) x = r * selectorFunction U f x := by
  unfold selectorFunction
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro V _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

def connectedBlockOp (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ) :
    ((I → Bool) → ℝ) →ₗ[ℝ] ((I → Bool) → ℝ) where
  toFun f x := ∑ U ∈ T, ell U x * selectorFunction U f x
  map_add' f g := by
    funext x
    change (∑ U ∈ T,ell U x * selectorFunction U (f+g) x) =
      (∑ U ∈ T,ell U x * selectorFunction U f x)+(∑ U ∈ T,ell U x * selectorFunction U g x)
    simp_rw [selectorFunction_add,mul_add,Finset.sum_add_distrib]
  map_smul' r f := by
    funext x
    change (∑ U ∈ T,ell U x * selectorFunction U (r • f) x) =
      r*(∑ U ∈ T,ell U x * selectorFunction U f x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    rw [selectorFunction_scale]
    ring

theorem connectedBlockOp_norm (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hell : ∀ U ∈ T, ∀ x, |ell U x| ≤ C)
    (f : (I → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : I → Bool) :
    |connectedBlockOp T ell f x| ≤ C*T.card := by
  change |∑ U ∈ T,ell U x * selectorFunction U f x| ≤ _
  calc
    _ ≤ ∑ U ∈ T, |ell U x * selectorFunction U f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ T,C := by
      apply Finset.sum_le_sum
      intro U hU
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hell U hU x)
        (selectorFunction_bound U f 1 hf x) (abs_nonneg _) hC
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem connectedBlockOp_zero (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (hT : ∀ U ∈ T,U.Nonempty) :
    connectedBlockOp T ell (fun _ => 1) = 0 := by
  funext x
  change (∑ U ∈ T,ell U x * selectorFunction U (fun _ => 1) x)=0
  apply Finset.sum_eq_zero
  intro U hU
  rw [selectorFunction_constant U (hT U hU),mul_zero]

def replaceCube {B : Type*} [DecidableEq B] (block : I → B) (b : B)
    (x y : I → Bool) : I → Bool := fun i => if block i=b then y i else x i

theorem connectedBlockOp_local {B : Type*} [DecidableEq B] (block : I → B) (b : B)
    (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (hlocal : ∀ U ∈ T,∀ i ∈ U,block i=b)
    (f : (I → Bool) → ℝ) (x : I → Bool) :
    connectedBlockOp T ell (fun y => f (replaceCube block b x y)) x =
      connectedBlockOp T ell f x := by
  change (∑ U ∈ T,ell U x*selectorFunction U (fun y => f (replaceCube block b x y)) x) =
    ∑ U ∈ T,ell U x*selectorFunction U f x
  apply Finset.sum_congr rfl
  intro U hU
  congr 1
  unfold selectorFunction
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  have he : replaceCube block b x (flipMask x V) = flipMask x V := by
    funext i
    by_cases hi : block i=b
    · simp [replaceCube,hi]
    · have hn : i ∉ V := fun h => hi (hlocal U hU i ((Finset.mem_powerset.mp hV) h))
      simp [replaceCube,hi,flipMask,hn]
  rw [he]

-- Exact finite partition estimate for the actual Walsh selector operators.
-- The partition may be any deterministic assignment; no probabilistic or
-- operator bound is supplied as an extra premise.
theorem connected_partition_bound {B : Type*} [Fintype B] [DecidableEq B]
    (block : I → B) (tag : Finset I → B) (T : Finset (Finset I))
    (ell : Finset I → (I → Bool) → ℝ) (h : ℕ) (N : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (p : Coeff I) (hp : Degree p h) (hb : Bounded p M)
    (hT : ∀ U ∈ T,U.Nonempty) (hell : ∀ U ∈ T,∀ x,|ell U x|≤C)
    (hlocal : ∀ U ∈ T,∀ i ∈ U,block i=tag U)
    (hcount : ∀ b,(T.filter (fun U=>tag U=b)).card≤N) (x : I → Bool) :
    |∑ U ∈ T,ell U x*ambientEval x (selector U p)| ≤ 2*(h:ℝ)^2*(C*N)*M := by
  classical
  let A := fun b => connectedBlockOp (T.filter (fun U=>tag U=b)) ell
  let v := fun b y => rowWeight (A b) x y
  have hz (b : B) : ∑ y,v b y=0 := by
    apply rowWeight_zero
    exact connectedBlockOp_zero _ _ (fun U hU=>hT U (Finset.mem_filter.mp hU).1)
  have hn (b : B) : ∑ y,|v b y|≤C*N := by
    apply rowWeight_norm
    intro f hf y
    have h1 := connectedBlockOp_norm (T.filter (fun U=>tag U=b)) ell C hC
      (fun U hU=>hell U (Finset.mem_filter.mp hU).1) f hf y
    exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount b) hC)
  have hrep (b : B) :
      A b (fun y=>ambientEval y p) x =
        ∑ y,v b y * ambientEval (replaceCube block b x y) p := by
    have he := connectedBlockOp_local block b (T.filter (fun U=>tag U=b)) ell
      (fun U hU i hi=> (hlocal U (Finset.mem_filter.mp hU).1 i hi).trans (Finset.mem_filter.mp hU).2)
      (fun y=>ambientEval y p) x
    change A b (fun y=>ambientEval (replaceCube block b x y) p) x =
      A b (fun y=>ambientEval y p) x at he
    rw [← he,rowWeight_apply]
  have hsum : (∑ U ∈ T,ell U x*ambientEval x (selector U p)) =
      ∑ b,A b (fun y=>ambientEval y p) x := by
    simp_rw [← selectorFunction_eval]
    change (∑ U ∈ T,ell U x*selectorFunction U (fun y=>ambientEval y p) x) =
      ∑ b,∑ U ∈ T.filter (fun U=>tag U=b),ell U x*selectorFunction U (fun y=>ambientEval y p) x
    exact (Finset.sum_fiberwise T tag _).symm
  rw [hsum]
  simp_rw [hrep]
  exact actual_cube_block_bound block p h hp x v (C*N) M (by positivity) hM hb hz hn

-- Equation (8) in its cover form, including the combinatorial factor.
-- Restricting T to an arbitrary subset of rows is allowed without a new proof.
theorem connected_operator_bound {B J : Type*} [Fintype B] [DecidableEq B]
    [Fintype J] [DecidableEq J] (cover : Finset J)
    (block : J → I → B) (assign : Finset I → J) (tag : Finset I → B)
    (T : Finset (Finset I)) (ell : Finset I → (I → Bool) → ℝ)
    (h u q : ℕ) (C M : ℝ) (hu : 0<u)
    (hC : 0≤C) (hM : 0≤M) (p : Coeff I) (hp : Degree p h) (hb : Bounded p M)
    (hsize : ∀ U ∈ T,U.card=u)
    (hell : ∀ U ∈ T,∀ x,|ell U x|≤C)
    (hassign : ∀ U ∈ T,assign U∈cover)
    (hlocal : ∀ U ∈ T,∀ i ∈ U,block (assign U) i=tag U)
    (hblock : ∀ j ∈ cover,∀ b,((univ : Finset I).filter (fun i=>block j i=b)).card≤q)
    (x : I → Bool) :
    |∑ U ∈ T,ell U x*ambientEval x (selector U p)| ≤
      2*(h:ℝ)^2*C*(q.choose u:ℝ)*cover.card*M := by
  classical
  let f := fun U=>ell U x*ambientEval x (selector U p)
  let Tj := fun j=>T.filter (fun U=>assign U=j)
  have hcount (j : J) (hj : j∈cover) (b : B) :
      ((Tj j).filter (fun U=>tag U=b)).card≤q.choose u := by
    let S := (univ : Finset I).filter (fun i=>block j i=b)
    have hsub : (Tj j).filter (fun U=>tag U=b) ⊆ S.powersetCard u := by
      intro U hU
      obtain ⟨hU',ht⟩ := Finset.mem_filter.mp hU
      obtain ⟨hUT,ha⟩ := Finset.mem_filter.mp hU'
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,hsize U hUT⟩
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [ha,ht] using hlocal U hUT i hi⟩
    calc
      _ ≤ (S.powersetCard u).card := Finset.card_le_card hsub
      _ = S.card.choose u := Finset.card_powersetCard
      _ ≤ q.choose u := Nat.choose_le_choose u (hblock j hj b)
  have hterm (j : J) (hj : j∈cover) :
      |∑ U ∈ Tj j,f U| ≤ 2*(h:ℝ)^2*(C*(q.choose u:ℝ))*M := by
    apply connected_partition_bound (block j) tag (Tj j) ell h (q.choose u) C M hC hM p hp hb
    · intro U hU
      exact Finset.card_pos.mp (by rw [hsize U (Finset.mem_filter.mp hU).1]; exact hu)
    · exact fun U hU=>hell U (Finset.mem_filter.mp hU).1
    · intro U hU i hi
      obtain ⟨hUT,ha⟩ := Finset.mem_filter.mp hU
      simpa [ha] using hlocal U hUT i hi
    · exact hcount j hj
  have hsum : ∑ U ∈ T,f U = ∑ j ∈ cover,∑ U ∈ Tj j,f U := by
    rw [← Finset.sum_fiberwise T assign f]
    symm
    apply Finset.sum_subset (Finset.subset_univ cover)
    intro j _ hj
    apply Finset.sum_eq_zero
    intro U hU
    obtain ⟨hUT,ha⟩ := Finset.mem_filter.mp hU
    exact False.elim (hj (ha ▸ hassign U hUT))
  change |∑ U ∈ T,f U|≤_
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ cover,|∑ U ∈ Tj j,f U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ cover,2*(h:ℝ)^2*(C*(q.choose u:ℝ))*M := Finset.sum_le_sum hterm
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.connected_operator_bound
