import Operator
import SignedBlock
import BlockRows
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV12.Selector
set_option maxHeartbeats 20000000

def flipMany {I : Type*} [DecidableEq I] (x : I → Bool) (T : Finset I) :
    I → Bool := fun i => if i ∈ T then !x i else x i

noncomputable def signedSelector {I : Type*} [DecidableEq I]
    (U : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  (∑ T ∈ U.powerset, (-1:ℝ)^T.card * f (flipMany x T)) / (2:ℝ)^U.card

private theorem flipMany_insert {I : Type*} [DecidableEq I] (i : I)
    (T : Finset I) (hi : i ∉ T) (x : I → Bool) :
    flipMany x (insert i T) = flipMany (flip x i) T := by
  funext j
  by_cases he : j=i
  · subst j
    simp [flipMany,flip,hi]
  · by_cases ht : j ∈ T <;> simp [flipMany,flip,he,ht]

theorem signedSelector_insert {I : Type*} [DecidableEq I] (i : I)
    (U : Finset I) (hi : i ∉ U) (f : (I → Bool) → ℝ) (x : I → Bool) :
    signedSelector (insert i U) f x =
      (signedSelector U f x-signedSelector U f (flip x i))/2 := by
  classical
  unfold signedSelector
  rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
  have he : (∑ T ∈ U.powerset, (-1:ℝ)^(insert i T).card * f (flipMany x (insert i T))) =
      -(∑ T ∈ U.powerset, (-1:ℝ)^T.card*f (flipMany (flip x i) T)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hn : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
    rw [Finset.card_insert_of_notMem hn,pow_succ,flipMany_insert i T hn]
    ring
  rw [he]
  ring

theorem signedSelector_eval {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (p : Coeff I) (x : I → Bool) :
    signedSelector U (fun y => ambientEval y p) x = ambientEval x (selector U p) := by
  classical
  induction U using Finset.induction_on generalizing x with
  | empty =>
    have he : selector (∅ : Finset I) p = p := by
      funext S
      simp [selector]
    rw [he]
    have hflip : flipMany x (∅ : Finset I) = x := by funext j; simp [flipMany]
    simp [signedSelector,hflip]
  | @insert i U hi ih =>
    rw [signedSelector_insert i U hi,ih x,ih (flip x i),selector_insert,selector_single_eval]

theorem signedSelector_norm {I : Type*} [DecidableEq I]
    (U : Finset I) (f : (I → Bool) → ℝ) (x : I → Bool) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ y, |f y| ≤ M) :
    |signedSelector U f x| ≤ M := by
  classical
  unfold signedSelector
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^U.card)]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ T ∈ U.powerset, |(-1:ℝ)^T.card*f (flipMany x T)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ U.powerset, M := by
      apply Finset.sum_le_sum
      intro T _
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hf _
    _ = M*(2:ℝ)^U.card := by
      simp [Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,mul_comm]

theorem signedSelector_constant {I : Type*} [DecidableEq I]
    (U : Finset I) (hn : U.Nonempty) (x : I → Bool) :
    signedSelector U (fun _ => 1) x = 0 := by
  obtain ⟨i,hi⟩ := hn
  rw [← Finset.insert_erase hi,signedSelector_insert i (U.erase i) (by simp)]
  have he (z : I → Bool) : signedSelector (U.erase i) (fun _ => 1) z =
      (∑ T ∈ (U.erase i).powerset, (-1:ℝ)^T.card)/(2:ℝ)^(U.erase i).card := by
    simp [signedSelector]
  rw [he x,he (flip x i),sub_self,zero_div]

noncomputable def localValue {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (ell : Coeff I) (x : I → Bool) : ℝ :=
  ∑ C ∈ U.powerset, ell C * monomial x C

-- Freeze the output row at x. This is a genuine value-coordinate linear
-- operator, not an assumed row kernel. Its input is the full block argument.
noncomputable def blockRowOp {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (ell : Finset I → Coeff I) (x : I → Bool) :
    ((I → Bool) → ℝ) →ₗ[ℝ] ((I → Bool) → ℝ) where
  toFun f := fun _ => ∑ U ∈ A, localValue U (ell U) x * signedSelector U f x
  map_add' f g := by
    funext z
    change (∑ U ∈ A, localValue U (ell U) x * signedSelector U (f+g) x) =
      (∑ U ∈ A, localValue U (ell U) x * signedSelector U f x) +
      ∑ U ∈ A, localValue U (ell U) x * signedSelector U g x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    simp only [signedSelector,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
    ring
  map_smul' r f := by
    funext z
    change (∑ U ∈ A, localValue U (ell U) x * signedSelector U (r • f) x) =
      r*(∑ U ∈ A, localValue U (ell U) x * signedSelector U f x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    simp only [signedSelector,Pi.smul_apply,smul_eq_mul]
    have he : (∑ T ∈ U.powerset, (-1:ℝ)^T.card*(r*f (flipMany x T))) =
        r*∑ T ∈ U.powerset, (-1:ℝ)^T.card*f (flipMany x T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [he]
    ring

private theorem blockRowOp_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (ell : Finset I → Coeff I) (x : I → Bool)
    (hne : ∀ U ∈ A,U.Nonempty) :
    blockRowOp A ell x (fun _ => 1) = 0 := by
  funext z
  change (∑ U ∈ A,localValue U (ell U) x*signedSelector U (fun _ => 1) x)=0
  apply Finset.sum_eq_zero
  intro U hU
  rw [signedSelector_constant U (hne U hU),mul_zero]

private theorem blockRowOp_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (ell : Finset I → Coeff I) (x : I → Bool)
    (c : ℝ) (hc : 0 ≤ c) (hell : ∀ U ∈ A, |localValue U (ell U) x| ≤ c)
    (f : (I → Bool) → ℝ) (hf : ∀ y, |f y| ≤ 1) (z : I → Bool) :
    |blockRowOp A ell x f z| ≤ c*A.card := by
  change |∑ U ∈ A,localValue U (ell U) x*signedSelector U f x| ≤ _
  calc
    _ ≤ ∑ U ∈ A,|localValue U (ell U) x*signedSelector U f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ A,c := by
      apply Finset.sum_le_sum
      intro U hU
      rw [abs_mul]
      simpa using mul_le_mul (hell U hU)
        (signedSelector_norm U f x 1 (by norm_num) hf) (abs_nonneg _) hc
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

private theorem signedSelector_replace {I B : Type*} [DecidableEq I] [DecidableEq B]
    (U : Finset I) (block : I → B) (b : B) (hU : ∀ i ∈ U,block i=b)
    (x : I → Bool) (f : (I → Bool) → ℝ) :
    signedSelector U (fun y => f (fun i => if block i=b then y i else x i)) x =
      signedSelector U f x := by
  unfold signedSelector
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  congr 1
  funext i
  by_cases hb : block i=b
  · simp [hb]
  · have hn : i ∉ T := fun hi => hb (hU i (Finset.mem_powerset.mp hT hi))
    simp [hb,flipMany,hn]

theorem connected_block_sum_bound {I B : Type*} [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B]
    (block : I → B) (A : B → Finset (Finset I)) (ell : Finset I → Coeff I)
    (u n h : ℕ) (hu : 0 < u)
    (hsize : ∀ b U, U ∈ A b → U.card = u)
    (hinside : ∀ b U, U ∈ A b → ∀ i ∈ U,block i=b)
    (hblock : ∀ b, (univ.filter (fun i => block i=b)).card ≤ n)
    (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hell : ∀ b U, U ∈ A b → ∀ x, |localValue U (ell U) x| ≤ c)
    (p : Coeff I) (hp : Degree p h) (hP : Bounded p M) (x : I → Bool) :
    |∑ b,∑ U ∈ A b,ambientEval x (localOp U (ell U) p)| ≤
      2*(h:ℝ)^2*(c*(n.choose u:ℝ))*M := by
  classical
  let R := fun b => blockRowOp (A b) ell x
  let v := fun b y => rowWeight (R b) x y
  have hcard (b : B) : (A b).card ≤ n.choose u := by
    have hsub : A b ⊆ (univ.filter (fun i => block i=b)).powersetCard u := by
      intro U hU
      apply Finset.mem_powersetCard.mpr
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,hinside b U hU i hi⟩,hsize b U hU⟩
    exact (Finset.card_le_card hsub).trans (by
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose u (hblock b))
  have hz (b : B) : ∑ y,v b y=0 := by
    apply rowWeight_zero (R b) _ x
    apply blockRowOp_zero
    intro U hU
    exact Finset.card_pos.mp (by rw [hsize b U hU]; exact hu)
  have hv (b : B) : ∑ y,|v b y| ≤ c*(n.choose u:ℝ) := by
    apply rowWeight_norm (R b) _ _ x
    intro f hf z
    exact (blockRowOp_norm (A b) ell x c hc (fun U hU => hell b U hU x) f hf z).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard b) hc)
  have he (b : B) :
      (∑ y,v b y * ambientEval (fun i => if block i=b then y i else x i) p) =
        ∑ U ∈ A b, ambientEval x (localOp U (ell U) p) := by
    change (∑ y,rowWeight (R b) x y *
      ambientEval (fun i => if block i=b then y i else x i) p) = _
    rw [← rowWeight_apply]
    change (∑ U ∈ A b,localValue U (ell U) x *
      signedSelector U (fun y => ambientEval (fun i => if block i=b then y i else x i) p) x) = _
    apply Finset.sum_congr rfl
    intro U hU
    rw [signedSelector_replace U block b (hinside b U hU),signedSelector_eval,local_eval]
    rfl
  have hb := Nightfall.TensorCharacterV12.ActualBlockSum.actual_cube_block_bound
    block p h hp x v (c*(n.choose u:ℝ)) M (by positivity) hM hP hz hv
  simp_rw [he] at hb
  exact hb

-- The full connected-family estimate for a given finite collection of
-- localization partitions. The tensor instance supplies the exact varying
-- site index set and n = Q^(u-2).
theorem localized_connected_operator_bound {I B J : Type*}
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (sites : Finset J) (block : J → I → B)
    (A : J → B → Finset (Finset I)) (ell : Finset I → Coeff I)
    (u n h : ℕ) (hu : 0 < u)
    (hsize : ∀ j ∈ sites,∀ b U, U ∈ A j b → U.card=u)
    (hinside : ∀ j ∈ sites,∀ b U, U ∈ A j b → ∀ i ∈ U,block j i=b)
    (hblock : ∀ j ∈ sites,∀ b,(univ.filter (fun i => block j i=b)).card ≤ n)
    (c M : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hell : ∀ j ∈ sites,∀ b U,U ∈ A j b → ∀ x,|localValue U (ell U) x| ≤ c)
    (p : Coeff I) (hp : Degree p h) (hP : Bounded p M) (x : I → Bool) :
    |∑ j ∈ sites,∑ b,∑ U ∈ A j b,ambientEval x (localOp U (ell U) p)| ≤
      2*(h:ℝ)^2*c*(n.choose u:ℝ)*sites.card*M := by
  calc
    _ ≤ ∑ j ∈ sites, |∑ b,∑ U ∈ A j b,ambientEval x (localOp U (ell U) p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ sites,2*(h:ℝ)^2*(c*(n.choose u:ℝ))*M := by
      apply Finset.sum_le_sum
      intro j hj
      exact connected_block_sum_bound (block j) (A j) ell u n h hu (hsize j hj)
        (hinside j hj) (hblock j hj) c M hc hM (hell j hj) p hp hP x
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.signedSelector_eval
#print axioms Nightfall.TensorCharacterV21.connected_block_sum_bound
#print axioms Nightfall.TensorCharacterV21.localized_connected_operator_bound
