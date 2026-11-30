import ScalarAssembly

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The truncation is evaluation with unread coordinates replaced by zero.
This yields the full ambient bound without a product measure interface. -/
theorem truncate_eval_zero (J : Finset I) (p : Poly I ℝ) (x : I → ℝ) :
    evaluate (truncate J p) x = evaluate p (fun i=>if i∈J then x i else 0) := by
  classical
  unfold evaluate
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S⊆J
  · rw [show truncate J p S=p S from if_pos h]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [h hi]
  · have hh : ∃ i∈S,i∉J := by
      by_contra! hn
      exact h hn
    obtain ⟨i,hi,hin⟩ := hh
    have hz : (∏ k∈S,if k∈J then x k else 0)=0 :=
      Finset.prod_eq_zero hi (by simp [hin])
    simp [truncate,h,hz]

theorem truncate_bounded (J : Finset I) (p : Poly I ℝ) (B : ℝ)
    (hp : Bounded p B) : Bounded (truncate J p) B := by
  intro x hx
  rw [Real.norm_eq_abs,truncate_eval_zero]
  apply scalar_box_bound p B hp
  intro i
  by_cases hi : i∈J
  · rcases hx i with h|h <;> simp [hi,h]
  · simp [hi]

def supportXor (S R : Finset I) : Finset I := (S\R)∪(R\S)

theorem supportXor_card (S R : Finset I) :
    (supportXor S R).card≤S.card+R.card := by
  unfold supportXor
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_le_card Finset.sdiff_subset))

theorem sign_square (x : I → ℝ) (hx : SignCube x) (i : I) : x i*x i=1 := by
  rcases hx i with h|h <;> simp [h]

/-- Multiplication of monomials on the full sign cube, not off cube. -/
theorem cubeMonomial_mul (S R : Finset I) (x : I → ℝ) (hx : SignCube x) :
    cubeMonomial S x*cubeMonomial R x=cubeMonomial (supportXor S R) x := by
  classical
  have hS : S\(S∩R)=S\R := by ext i; simp; tauto
  have hR : R\(S∩R)=R\S := by ext i; simp; tauto
  have hs : (∏ i∈S\R,x i)*(∏ i∈S∩R,x i)=∏ i∈S,x i := by
    simpa [hS] using Finset.prod_sdiff (f:=x) (s₁:=S∩R) (s₂:=S) Finset.inter_subset_left
  have hr : (∏ i∈R\S,x i)*(∏ i∈S∩R,x i)=∏ i∈R,x i := by
    simpa [hR] using Finset.prod_sdiff (f:=x) (s₁:=S∩R) (s₂:=R) Finset.inter_subset_right
  have hd : Disjoint (S\R) (R\S) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hsq : (∏ i∈S∩R,x i)*(∏ i∈S∩R,x i)=1 := by
    rw [← Finset.prod_mul_distrib]
    simp [sign_square x hx]
  unfold cubeMonomial supportXor
  rw [Finset.prod_union hd,← hs,← hr]
  calc
    _ = (∏ i∈S\R,x i)*(∏ i∈R\S,x i)*
        ((∏ i∈S∩R,x i)*(∏ i∈S∩R,x i)) := by ring
    _ = _ := by rw [hsq,mul_one]

def cubeMultiply (p g : Poly I ℝ) : Poly I ℝ :=
  fun T=>∑ S : Finset I,∑ R : Finset I,
    if supportXor S R=T then p S*g R else 0

theorem cubeMultiply_degree (p g : Poly I ℝ) (d e : ℕ)
    (hp : Degree d p) (hg : Degree e g) : Degree (d+e) (cubeMultiply p g) := by
  intro T hT
  unfold cubeMultiply
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro R _
  by_cases h : supportXor S R=T
  · by_cases hs : S.card≤d
    · have hr : e<R.card := by
        have hh := supportXor_card S R
        rw [h] at hh
        omega
      simp [h,hg R hr]
    · simp [h,hp S (Nat.lt_of_not_ge hs)]
  · simp [h]

theorem cubeMultiply_eval (p g : Poly I ℝ) (x : I → ℝ) (hx : SignCube x) :
    evaluate (cubeMultiply p g) x=evaluate p x*evaluate g x := by
  classical
  calc
    _ = ∑ T : Finset I,∑ S : Finset I,∑ R : Finset I,
        cubeMonomial T x*(if supportXor S R=T then p S*g R else 0) := by
          simp [evaluate,cubeMultiply,cubeMonomial,smul_eq_mul,Finset.mul_sum]
    _ = ∑ S : Finset I,∑ R : Finset I,∑ T : Finset I,
        cubeMonomial T x*(if supportXor S R=T then p S*g R else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_comm]
    _ = ∑ S : Finset I,∑ R : Finset I,cubeMonomial (supportXor S R) x*(p S*g R) := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro R _
          simp [mul_ite]
    _ = _ := by
          simp only [← cubeMonomial_mul _ _ x hx,evaluate,smul_eq_mul,
            Finset.sum_mul,Finset.mul_sum,cubeMonomial]
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro R _
          ring

theorem evaluate_sub_scalar (p g : Poly I ℝ) (x : I → ℝ) :
    evaluate (p-g) x=evaluate p x-evaluate g x := by
  simp [evaluate,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem loss_test (d : ℕ) : LossTestClaim (I:=I) d := by
  intro p g hp hg
  have hdegree : Degree d (p-g) := by
    intro S hS
    simp [hp S hS,hg S hS]
  refine ⟨cubeMultiply (p-g) (p-g),?_,?_⟩
  · simpa [two_mul] using cubeMultiply_degree (p-g) (p-g) d d hdegree hdegree
  · intro x hx
    rw [cubeMultiply_eval _ _ x hx,evaluate_sub_scalar,pow_two]

abbrev SignAssignment (I : Type*) := I → Bool

def toSigns (x : SignAssignment I) : I → ℝ := fun i=>if x i then 1 else -1

theorem toSigns_cube (x : SignAssignment I) : SignCube (toSigns x) := by
  intro i; cases h:x i <;> simp [toSigns,h]

/-- An upper bound on the exact bounded degree-k discrepancy, stated
using the universal test definition of the manuscript's supremum. -/
def DiscrepancyBound (μ ν : Law (SignAssignment I)) (k : ℕ) (Δ : ℝ) : Prop :=
  ∀ p : Poly I ℝ, Degree k p →
    (∀ x, SignCube x → evaluate p x ∈ Set.Icc (0:ℝ) 1) →
    |expect ν (fun x=>evaluate p (toSigns x)) -
     expect μ (fun x=>evaluate p (toSigns x))|≤Δ

/-- Actual bounded polynomial loss-test bridge for the depth-independent
transfer theorem. The reference risk is the guarantee of the scalar
observation theorem; no degree or discrepancy hypothesis is hidden. -/
theorem fixed_degree_shift (μ ν : Law (SignAssignment I)) (p g : Poly I ℝ)
    (d : ℕ) (B η Δ : ℝ) (hB : 0≤B) (hp : Degree d p) (hg : Degree d g)
    (hp01 : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (hgb : Bounded g B)
    (hμ : expect μ (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)≤η)
    (hΔ : DiscrepancyBound μ ν (2*d) Δ) :
    expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)
      ≤η+(1+B)^2*Δ := by
  obtain ⟨loss,hdegree,hval⟩ := loss_test (I:=I) d p g hp hg
  let C := (1+B)^2
  have hC : 0<C := by dsimp [C]; positivity
  let test : Poly I ℝ := fun S=>loss S/C
  have htest : Degree (2*d) test := by
    intro S hS; simp [test,hdegree S hS]
  have hev (x : I→ℝ) (hx : SignCube x) :
      evaluate test x=(evaluate p x-evaluate g x)^2/C := by
    rw [← hval x hx]
    unfold evaluate
    simp only [test,smul_eq_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have htest01 (x : I→ℝ) (hx : SignCube x) :
      evaluate test x∈Set.Icc (0:ℝ) 1 := by
    rw [hev x hx]
    refine ⟨by positivity,?_⟩
    apply (div_le_iff₀ hC).2
    have h := hp01 x hx
    have ha : |evaluate p x|≤1 := by simpa [abs_of_nonneg h.1] using h.2
    have hb : |evaluate g x|≤B := hgb x hx
    have hh := (abs_sub _ _).trans (add_le_add ha hb)
    dsimp [C]
    nlinarith [abs_nonneg (evaluate p x-evaluate g x),
      sq_abs (evaluate p x-evaluate g x)]
  have hh := hΔ test htest htest01
  simp_rw [hev _ (toSigns_cube _)] at hh
  exact normalized_loss_transfer μ ν
    (fun x=>evaluate p (toSigns x)) (fun x=>evaluate g (toSigns x))
    C η Δ hC (fun x=>hp01 _ (toSigns_cube x)) hμ hh

end
end Nightfall.BinaryCharacterV1
