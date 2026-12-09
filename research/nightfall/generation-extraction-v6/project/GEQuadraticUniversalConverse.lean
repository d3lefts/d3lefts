import GEQuadraticCubeDegree
import GEQuadraticBoundedSignForm
import GEQuadraticKrivineRealization

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Nightfall.ProductSpace.RowBound Nightfall.GEv6.OneQuery
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def quadraticConverseScale : ℝ := 1/(PaperLib.Matrix.krivineConst*3+1)

theorem quadratic_converse_scale_range :
    0 < quadraticConverseScale ∧ quadraticConverseScale ≤ 1 := by
  have h := PaperLib.Matrix.krivineConst_pos
  unfold quadraticConverseScale
  have hp : 0 < PaperLib.Matrix.krivineConst*3+1 := by positivity
  exact ⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).2 (by linarith)⟩

def identityPhaseSign (x : I → Bool) (j : Option I) : ℝ :=
  j.elim 1 (fun i => boolSign (x i))

theorem boolSign_realizes_each_sign (u : ℝ) (hu : u=1 ∨ u = -1) :
    boolSign (decide (u=1)) = u := by rcases hu with rfl | rfl <;> norm_num [boolSign]

theorem sign_disjunction_of_sq_eq_one (u : ℝ) (hu : u^2=1) :
    u=1 ∨ u = -1 := by
  have h : (u-1)*(u+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

/-- The uniform degree-two converse on the manuscript's entire globally
bounded target class. The extra index has the identity phase. All effects
are in the actual complex phase-query model, not a surrogate norm test. -/
theorem bounded_quadratic_realized_one_query
    (f : (I → Bool) → ℝ) (hdeg : HasProdDegreeLE f 2)
    (hb : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    ∃ w : Option I → ℝ, (∀ j,0 < w j) ∧ (∑ j,w j=1) ∧
      ∃ K : Option I → Option I → ℂ, IsEffect K ∧
        ∀ x : I → Bool,
          (qform K (fun j => (signedAmplitude w (identityPhaseSign x) j : ℂ))).re =
            quadraticConverseScale*f x+(1-quadraticConverseScale)/2 := by
  classical
  obtain ⟨b,a,Q,hf⟩ := product_degree_two_has_cube_quadratic f hdeg
  let A := fun i => 2*a i
  let R : Matrix I I ℝ := fun i j => 2*Q i j
  let M := homogeneousMatrix (2*b-1) A R
  have hscale (z : I → ℝ) :
      (2*b-1)+(∑ i,A i*z i)+qbilin R z z =
        2*(b+(∑ i,a i*z i)+qbilin Q z z)-1 := by
    have ha : (∑ i,A i*z i)=2*(∑ i,a i*z i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [A]; ring
    have hq : qbilin R z z=2*qbilin Q z z := by
      unfold qbilin
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [R]; ring
    rw [ha,hq]
    ring
  have hpoly (z : I → ℝ) (hz : ∀ i,z i^2=1) :
      |(2*b-1)+(∑ i,A i*z i)+qbilin R z z| ≤ 1 := by
    let x := fun i => decide (z i=1)
    have hsign : (fun i => boolSign (x i))=z :=
      funext fun i => boolSign_realizes_each_sign (z i) (sign_disjunction_of_sq_eq_one _ (hz i))
    have he := hf x
    have hpt (i : I) : boolSign (x i)=z i := congrFun hsign i
    simp only [hpt] at he
    rw [hscale,← he,abs_le]
    constructor <;> linarith [(hb x).1,(hb x).2]
  have hM (z : Option I → ℝ) (hz : ∀ i,z i=1 ∨ z i = -1) : |qbilin M z z|≤1 :=
    homogeneous_sign_bound (2*b-1) A R hpoly z (fun i => by
      rcases hz i with h | h <;> rw [h] <;> norm_num)
  obtain ⟨W,hW,hsame,hbound⟩ := sign_form_bounded_bilinear_representative M none hM
  have hN : PaperLib.Matrix.signBilinearNorm W ≤ 3 :=
    (PaperLib.Matrix.signBilinearNorm_le_iff (by norm_num : (0:ℝ)≤3)).2 hbound
  obtain ⟨w,hw,hw1,K,hK,ha⟩ := sign_norm_realization W hW 3 (by norm_num) hN
  refine ⟨w,hw,hw1,K,hK,?_⟩
  intro x
  let z := identityPhaseSign x
  have hzs (j : Option I) : z j =1 ∨ z j = -1 := by
    cases j with
    | none => exact Or.inl rfl
    | some i => cases h : x i <;> simp [z,identityPhaseSign,boolSign,h]
  have hz2 (j : Option I) : z j^2=1 := by
    rcases hzs j with h | h <;> rw [h] <;> norm_num
  rw [ha z hz2,hsame z hzs]
  have hMz : qbilin M z z = 2*f x-1 := by
    unfold M
    rw [homogeneous_matrix_eval]
    change (2*b-1)*(1:ℝ)^2+1*(∑ i,A i*boolSign (x i))+
      qbilin R (fun i => boolSign (x i)) (fun i => boolSign (x i)) = _
    rw [one_pow,mul_one,one_mul,hscale,← hf x]
  rw [hMz]
  unfold quadraticConverseScale
  ring

end
end Nightfall.GEv6.QuadraticTransfer
