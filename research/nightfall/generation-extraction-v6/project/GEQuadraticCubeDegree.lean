import GEQuadraticHomogeneousSign
import ProductRowBound

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Nightfall.ProductSpace.RowBound
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem indicator_sign (a b : Bool) :
    (if a=b then (1:ℝ) else 0) = (1+boolSign a*boolSign b)/2 := by
  cases a <;> cases b <;> norm_num [boolSign]

def HasCubeQuadratic (f : (I → Bool) → ℝ) : Prop :=
  ∃ (b : ℝ) (a : I → ℝ) (Q : Matrix I I ℝ),
    ∀ x, f x = b+(∑ i,a i*boolSign (x i))+
      qbilin Q (fun i => boolSign (x i)) (fun i => boolSign (x i))

theorem cube_quadratic_zero : HasCubeQuadratic (fun _ : I → Bool => 0) := by
  exact ⟨0,fun _ => 0,fun _ _ => 0,by simp [qbilin]⟩

theorem cube_quadratic_add {f g : (I → Bool) → ℝ}
    (hf : HasCubeQuadratic f) (hg : HasCubeQuadratic g) :
    HasCubeQuadratic (fun x => f x+g x) := by
  rcases hf with ⟨b,a,Q,h⟩
  rcases hg with ⟨c,u,R,hh⟩
  refine ⟨b+c,fun i => a i+u i,fun i j => Q i j+R i j,?_⟩
  intro x
  beta_reduce
  rw [h,hh]
  simp only [qbilin,add_mul,Finset.sum_add_distrib]
  ring

theorem cube_quadratic_scale {f : (I → Bool) → ℝ} (c : ℝ)
    (hf : HasCubeQuadratic f) : HasCubeQuadratic (fun x => c*f x) := by
  rcases hf with ⟨b,a,Q,h⟩
  refine ⟨c*b,fun i => c*a i,fun i j => c*Q i j,?_⟩
  intro x
  beta_reduce
  rw [h]
  simp only [qbilin,mul_add,Finset.mul_sum,mul_assoc]

theorem cube_quadratic_sum {L : Type} (S : Finset L) (f : L → (I → Bool) → ℝ)
    (h : ∀ i ∈ S,HasCubeQuadratic (f i)) :
    HasCubeQuadratic (fun x => ∑ i ∈ S,f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (cube_quadratic_zero (I := I))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact cube_quadratic_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- An exact indicator on at most two paid coordinates expands into a
constant, linear coefficients, and a degree-two sign matrix. -/
theorem small_indicator_cube_quadratic
    (S : Finset I) (u : I → Bool) (hS : S.card ≤ 2) :
    HasCubeQuadratic (indMono S u) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hp
  · have hs := Finset.card_eq_zero.mp h0
    subst S
    exact ⟨1,fun _ => 0,fun _ _ => 0,by simp [qbilin,indMono]⟩
  by_cases h1 : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨1/2,fun j => if j=i then boolSign (u i)/2 else 0,fun _ _ => 0,?_⟩
    intro x
    simp only [indMono,Finset.prod_singleton,qbilin,zero_mul,Finset.sum_const_zero,add_zero,
      ite_mul]
    rw [Finset.sum_ite_eq',if_pos (mem_univ i),indicator_sign]
    ring
  · have h2 : S.card=2 := by omega
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h2
    let a : I → ℝ := fun k =>
      (if k=i then boolSign (u i)/4 else 0)+(if k=j then boolSign (u j)/4 else 0)
    let Q : Matrix I I ℝ := fun k l =>
      if k=i ∧ l=j then boolSign (u i)*boolSign (u j)/4 else 0
    refine ⟨1/4,a,Q,?_⟩
    intro x
    have ha : (∑ k,a k*boolSign (x k)) =
        boolSign (u i)/4*boolSign (x i)+boolSign (u j)/4*boolSign (x j) := by
      simp only [a,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
        Finset.sum_ite_eq',mem_univ,if_true]
    have hq : qbilin Q (fun k => boolSign (x k)) (fun k => boolSign (x k)) =
        boolSign (u i)*boolSign (u j)/4*boolSign (x i)*boolSign (x j) := by
      unfold qbilin Q
      simp_rw [ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
      simp [Finset.sum_ite_eq',Finset.mem_univ]
    rw [ha,hq]
    have hmem : i ∉ ({j} : Finset I) := by simpa using hij
    simp only [indMono,Finset.prod_insert hmem,Finset.prod_singleton,indicator_sign]
    ring

theorem product_degree_two_has_cube_quadratic
    (f : (I → Bool) → ℝ) (hf : HasProdDegreeLE f 2) : HasCubeQuadratic f := by
  classical
  rcases hf with ⟨a,ha,hf⟩
  have h := cube_quadratic_sum univ (fun S x => ∑ u, a S u * indMono S u x)
    (fun S _ => cube_quadratic_sum univ (fun u x => a S u*indMono S u x)
      (fun u _ => by
        by_cases hs : S.card ≤ 2
        · exact cube_quadratic_scale (a S u) (small_indicator_cube_quadratic S u hs)
        · have hz : a S u = 0 := ha S (by omega) u
          simpa [hz] using (cube_quadratic_zero (I := I))))
  have he : f = fun x => ∑ S,∑ u,a S u*indMono S u x := funext hf
  rw [he]
  exact h

end
end Nightfall.GEv6.QuadraticTransfer
