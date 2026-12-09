import GEQuadraticBilinearBridge
import Mathlib.Analysis.LocallyConvex.Separation

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev DiagonalPair (I : Type) := (I → ℝ) × ℝ

def strictDiagonalViolation (C : ℝ) : Set (DiagonalPair I) :=
  {z | ∀ i, C*z.1 i < z.2}

theorem strict_diagonal_violation_open (C : ℝ) :
    IsOpen (strictDiagonalViolation (I := I) C) := by
  have h : strictDiagonalViolation (I := I) C =
      ⋂ i : I, {z : DiagonalPair I | C*z.1 i < z.2} := by ext z; simp [strictDiagonalViolation]
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (continuous_const.mul ((continuous_apply i).comp continuous_fst)) continuous_snd

theorem strict_diagonal_violation_convex (C : ℝ) :
    Convex ℝ (strictDiagonalViolation (I := I) C) := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  change C*(a*x.1 i+b*y.1 i) < a*x.2+b*y.2
  rcases ha.eq_or_lt with h | h
  · have hb' : b = 1 := by linarith
    simp [← h,hb',hy']
  · have h1 := mul_lt_mul_of_pos_left hx' h
    have h2 := mul_le_mul_of_nonneg_left hy'.le hb
    linarith

def signedQuadraticGraph (M : Matrix I I ℝ) : Set (DiagonalPair I) :=
  {z | ∃ (x : I → ℝ) (s : ℝ), (s=1 ∨ s = -1) ∧
      z=((fun i => x i^2),s*qbilin M x x)}

/-- A separation of the finite signed quadratic cone yields one honest
nonnegative diagonal, with the same trace as the separating budget. -/
theorem diagonal_from_signed_graph_separation (M : Matrix I I ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdis : Disjoint (strictDiagonalViolation (I := I) C)
      (convexHull ℝ (signedQuadraticGraph M))) :
    ∃ w : I → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,w i=C) ∧
      ∀ x : I → ℝ, |qbilin M x x| ≤ ∑ i,w i*x i^2 := by
  let E := DiagonalPair I
  obtain ⟨l,u,hBad,hGraph⟩ := geometric_hahn_banach_open
    (strict_diagonal_violation_convex (I := I) C)
    (strict_diagonal_violation_open (I := I) C)
    (convex_convexHull ℝ (signedQuadraticGraph M)) hdis
  have hzero : (0:E) ∈ convexHull ℝ (signedQuadraticGraph M) := by
    apply subset_convexHull ℝ _
    exact ⟨fun _ => 0,1,Or.inl rfl,by ext i <;> simp [qbilin]⟩
  have hu : u ≤ 0 := by simpa using hGraph 0 hzero
  let e : E := (0,1)
  let k := -l e
  have hke : e ∈ strictDiagonalViolation (I := I) C := by
    intro i
    change C*0<1
    simp
  have hk : 0 < k := by
    dsimp [k]
    linarith [hBad e hke]
  have heval (v : ℝ) : l ((0,v) : E) = -k*v := by
    have hel : ((0,v):E)=v • e := by
      apply Prod.ext
      · funext i
        change (0:ℝ) = v*0
        simp
      · change v = v*1
        simp
    rw [hel,map_smul]
    change v*l e = _
    dsimp [k]
    ring
  have hu0 : u = 0 := by
    apply le_antisymm hu
    by_contra! hn
    let v := (-u)/(2*k)
    have hv : 0 < v := div_pos (by linarith) (by positivity)
    have hmem : ((0,v) : E) ∈ strictDiagonalViolation (I := I) C := by
      intro i
      change C*0 < v
      rwa [mul_zero]
    have hh := hBad (0,v) hmem
    rw [heval] at hh
    have heq : -k*v=u/2 := by
      dsimp [v]
      field_simp
    rw [heq] at hh
    linarith
  have hclosed (z : E) (hz : ∀ i,C*z.1 i ≤ z.2) : l z ≤ 0 := by
    by_contra! hn
    let v := l z/(2*k)
    have hv : 0 < v := div_pos hn (by positivity)
    have hmem : z+((0,v):E) ∈ strictDiagonalViolation (I := I) C := by
      intro i
      change C*(z.1 i+0) < z.2+v
      rw [add_zero]
      exact (hz i).trans_lt (by linarith)
    have hh := hBad _ hmem
    rw [map_add,heval,hu0] at hh
    have heq : -k*v=-(l z)/2 := by
      dsimp [v]
      field_simp
    rw [heq] at hh
    linarith
  let ei : I → I → ℝ := fun i j => if j=i then 1 else 0
  let a := fun i => l ((ei i,0):E)
  have hexpand (z : E) : l z = (∑ i,a i*z.1 i)-k*z.2 := by
    have hdecomp : z = (∑ i, z.1 i • ((ei i,0):E)) + ((0,z.2):E) := by
      apply Prod.ext
      · funext j
        simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,add_zero]
        simp [ei,mul_ite,Finset.sum_ite_eq,mul_one]
      · simp [Prod.snd_sum]
    calc
      l z = l ((∑ i, z.1 i • ((ei i,0):E)) + ((0,z.2):E)) := congrArg l hdecomp
      _ = _ := by
        rw [map_add,map_sum,heval]
        simp only [map_smul,smul_eq_mul,a]
        conv_lhs => rw [show (∑ i,z.1 i*l ((ei i,0):E)) = ∑ i,l ((ei i,0):E)*z.1 i by
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
        ring
  have ha (i : I) : 0 ≤ a i := by
    have hh := hclosed ((-ei i,0):E) (fun j => by
      change C * -(ei i j) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos hC (neg_nonpos.mpr (by
        dsimp [ei]; split <;> norm_num)))
    have hN : ((-ei i,0):E) = -((ei i,0):E) := by
      apply Prod.ext
      · rfl
      · change (0:ℝ) = -0
        simp
    rw [hN,map_neg] at hh
    exact neg_nonpos.mp hh
  have hsum : ∑ i,a i=k*C := by
    have hplus := hclosed ((fun _ => 1,C):E) (fun _ => by simp)
    have hminus := hclosed ((fun _ => -1,-C):E) (fun _ => by simp)
    rw [hexpand] at hplus hminus
    simp only [mul_one,mul_neg,Finset.sum_neg_distrib] at hplus hminus
    linarith
  let w := fun i => a i/k
  refine ⟨w,fun i => div_nonneg (ha i) hk.le,?_,?_⟩
  · dsimp [w]
    rw [← Finset.sum_div,hsum]
    field_simp
  · intro x
    have hbound (s : ℝ) (hs : s=1 ∨ s = -1) :
        s*qbilin M x x ≤ ∑ i,w i*x i^2 := by
      let z : E := (fun i => x i^2,s*qbilin M x x)
      have hz : z ∈ convexHull ℝ (signedQuadraticGraph M) :=
        subset_convexHull ℝ _ ⟨x,s,hs,rfl⟩
      have h := hGraph z hz
      rw [hu0,hexpand] at h
      change 0 ≤ (∑ i,a i*x i^2)-k*(s*qbilin M x x) at h
      have h' : s*qbilin M x x ≤ (∑ i,a i*x i^2)/k :=
        (le_div_iff₀ hk).2 (by linarith [mul_comm k (s*qbilin M x x)])
      refine h'.trans_eq ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
    have h1 := hbound 1 (Or.inl rfl)
    have h2 := hbound (-1) (Or.inr rfl)
    rw [abs_le]
    constructor <;> linarith

end
end Nightfall.GEv6.QuadraticTransfer
