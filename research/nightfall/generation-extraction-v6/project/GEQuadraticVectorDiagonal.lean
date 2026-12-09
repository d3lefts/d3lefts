import GEQuadraticDiagonalSeparation
import Mathlib.Analysis.Convex.Combination

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def finiteVectorBound (M : Matrix I I ℝ) (C : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] (u v : I → T → ℝ),
    (∀ i, ∑ t,u i t^2 ≤ 1) → (∀ i, ∑ t,v i t^2 ≤ 1) →
    |∑ i,∑ j,M i j*(∑ t,u i t*v j t)| ≤ C

/-- The separating diagonal follows from a finite vector bound. Signed
convex combinations use the same coordinate norms on both sides. -/
theorem vector_bound_yields_diagonal (M : Matrix I I ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hv : finiteVectorBound M C) :
    ∃ w : I → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,w i=C) ∧
      ∀ x : I → ℝ, |qbilin M x x| ≤ ∑ i,w i*x i^2 := by
  classical
  apply diagonal_from_signed_graph_separation M C hC
  rw [Set.disjoint_left]
  intro z hb hg
  obtain ⟨T,iT,p,y,hp,_,hy,he⟩ := mem_convexHull_iff_exists_fintype.mp hg
  letI : Fintype T := iT
  change ∀ t, ∃ (x : I → ℝ) (s : ℝ), (s=1 ∨ s = -1) ∧
    y t=((fun i => x i^2),s*qbilin M x x) at hy
  choose x s hs hy using hy
  have h1 (i : I) : z.1 i=∑ t,p t*(x t i)^2 := by
    have hh := congrArg (fun e : DiagonalPair I => e.1 i) he.symm
    simpa [hy,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  have h2 : z.2=∑ t,p t*s t*qbilin M (x t) (x t) := by
    have hh := congrArg (fun e : DiagonalPair I => e.2) he.symm
    simpa [hy,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,mul_assoc] using hh
  obtain ⟨i0,_,hi0⟩ := Finset.exists_max_image (univ : Finset I) z.1 univ_nonempty
  let R := z.1 i0
  have hR : 0 ≤ R := by
    change 0 ≤ z.1 i0
    rw [h1]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hp t) (sq_nonneg _)
  have hb0 : C*R < z.2 := hb i0
  let L := R+(z.2-C*R)/(2*(C+1))
  have hh : 0 < z.2-C*R := sub_pos.mpr hb0
  have hL : 0 < L := by dsimp [L]; positivity
  have hRL : R ≤ L := le_add_of_nonneg_right (div_nonneg hh.le (by positivity))
  have hCL : C*L < z.2 := by
    have hpC : 0 < 2*(C+1) := by positivity
    have hratio : C*((z.2-C*R)/(2*(C+1))) < z.2-C*R := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hpC).2
      have hp2 : C < 2*(C+1) := by linarith
      exact mul_lt_mul_of_pos_right hp2 hh |>.trans_eq (by ring)
    dsimp [L]
    rw [mul_add]
    linarith
  let u := fun i t => Real.sqrt (p t)*x t i/Real.sqrt L
  let v := fun i t => s t*Real.sqrt (p t)*x t i/Real.sqrt L
  have hs2 (t : T) : (s t)^2=1 := by rcases hs t with h | h <;> rw [h] <;> norm_num
  have hu (i : I) : ∑ t,u i t^2 ≤ 1 := by
    calc
      _ = z.1 i/L := by
        rw [h1,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        simp [u,div_pow,mul_pow,Real.sq_sqrt (hp t),Real.sq_sqrt hL.le]
      _ ≤ 1 := (div_le_iff₀ hL).2 (by simpa using (hi0 i (mem_univ i)).trans hRL)
  have hvv (i : I) : ∑ t,v i t^2 ≤ 1 := by
    have heq (t : T) : v i t^2=u i t^2 := by
      simp [u,v,div_pow,mul_pow,hs2]
    simpa only [heq] using hu i
  have hval : z.2 = L*(∑ i,∑ j,M i j*(∑ t,u i t*v j t)) := by
    rw [h2]
    simp_rw [qbilin,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    dsimp [u,v]
    have hL' := Real.sq_sqrt hL.le
    have hp' := Real.sq_sqrt (hp t)
    have hsn := (Real.sqrt_pos.2 hL).ne'
    field_simp [hsn]
    rw [hL',hp']
    ring
  have hV := (abs_le.mp (hv T u v hu hvv)).2
  have hV' := mul_le_mul_of_nonneg_left hV hL.le
  rw [← hval,mul_comm L C] at hV'
  exact (not_lt_of_ge hV') hCL

end
end Nightfall.GEv6.QuadraticTransfer
