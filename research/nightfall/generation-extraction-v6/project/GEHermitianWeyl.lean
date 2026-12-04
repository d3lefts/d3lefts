import GEWeylCompositional
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! §8.4. Rephase the Weyl matrices to self-adjoint involutions. Their
orthogonality gives the real Hermitian rank and a concrete missing
observable direction rather than merely a complex dimension count. -/
namespace Nightfall.GEv6.HermitianWeyl
open Finset Classical
open Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.WeylRank
noncomputable section

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))
abbrev Index := C × Module.Dual (ZMod 2) C

theorem code_add_self (g : C) : g+g=0 := by
  apply Subtype.ext
  funext i
  change (g:Word n) i + (g:Word n) i = 0
  rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem dual_add_self (l : Module.Dual (ZMod 2) C) : l+l=0 := by
  ext g
  change l g + l g = 0
  rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem weyl_adjoint (g : C) (l : Module.Dual (ZMod 2) C) :
    (weylT C g l).conjTranspose = sgn (l g) • weylT C g l := by
  ext p q
  have he : q=p+g ↔ p=q+g := by
    constructor <;> intro h
    · rw [h,add_assoc,code_add_self C,add_zero]
    · rw [h,add_assoc,code_add_self C,add_zero]
  change star (if q=p+g then sgn (l p) else 0) =
    sgn (l g) * (if p=q+g then sgn (l q) else 0)
  by_cases h : p=q+g
  · rw [if_pos (he.mpr h),if_pos h,star_sgn,h,map_add,sgn_add,mul_comm]
  · rw [if_neg (fun hq => h (he.mp hq)),if_neg h,star_zero,mul_zero]

def phase (a : Index C) : ℂ := if a.2 a.1=0 then 1 else Complex.I

def herm (a : Index C) : Matrix C C ℂ := phase C a • weylT C a.1 a.2

theorem phase_norm (a : Index C) : star (phase C a)*phase C a=1 := by
  unfold phase
  split_ifs <;> simp [Complex.star_def,Complex.I_mul_I]

theorem phase_square (a : Index C) :
    phase C a * phase C a * sgn (a.2 a.1)=1 := by
  unfold phase sgn
  split_ifs <;> simp [Complex.I_mul_I]

theorem phase_adjoint (a : Index C) :
    star (phase C a)*sgn (a.2 a.1)=phase C a := by
  unfold phase sgn
  split_ifs <;> simp [Complex.star_def]

theorem herm_selfAdjoint (a : Index C) :
    (herm C a).conjTranspose = herm C a := by
  unfold herm
  rw [Matrix.conjTranspose_smul,weyl_adjoint,smul_smul,phase_adjoint]

theorem herm_square (a : Index C) : herm C a * herm C a = 1 := by
  unfold herm
  rw [Matrix.smul_mul,Matrix.mul_smul,weyl_mul,smul_smul,smul_smul,
    code_add_self,dual_add_self,weyl_zero]
  rw [phase_square, one_smul]

theorem herm_zero : herm C (0,0)=1 := by
  simp [herm,phase,weyl_zero]

theorem hs_smul_first (c : ℂ) (A B : Matrix C C ℂ) :
    hs C (c • A) B = star c * hs C A B := by
  unfold hs
  simp only [Matrix.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem hs_smul_second (c : ℂ) (A B : Matrix C C ℂ) :
    hs C A (c • B) = c * hs C A B := by
  exact (hsL C A).map_smul c B

theorem hs_herm (a b : Index C) :
    hs C (herm C a) (herm C b) =
      if a=b then (Fintype.card C:ℂ) else 0 := by
  unfold herm
  rw [hs_smul_first,hs_smul_second,hs_weyl]
  by_cases h : a=b
  · subst b
    simp only [if_pos rfl,and_self,mul_assoc]
    have he := phase_norm C a
    calc
      star (phase C a) * (phase C a * (Fintype.card C:ℂ)) =
          (star (phase C a)*phase C a)*(Fintype.card C:ℂ) := by ring
      _ = _ := by rw [he, one_mul]; simp
  · have hn : ¬ (a.1=b.1 ∧ a.2=b.2) := fun he => h (Prod.ext he.1 he.2)
    rw [if_neg hn,if_neg h,mul_zero,mul_zero]

theorem herm_nonzero (a : Index C) : herm C a ≠ 0 := by
  intro h
  have he := hs_herm C a a
  rw [if_pos rfl,h] at he
  have hc : (Fintype.card C:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply hc
  simpa [hs] using he.symm

theorem hs_hermitian_real (A B : Matrix C C ℂ)
    (hA : A.conjTranspose=A) (hB : B.conjTranspose=B) :
    star (hs C A B)=hs C A B := by
  unfold hs
  change (starRingEnd ℂ) (∑ p : C, ∑ q : C, star (A p q) * B p q) = _
  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have ha := congrArg (fun M : Matrix C C ℂ => M p q) hA
  have hb := congrArg (fun M : Matrix C C ℂ => M p q) hB
  change star (A q p)=A p q at ha
  change star (B q p)=B p q at hb
  change A q p * star (B q p) = star (A p q) * B p q
  rw [hb, ← ha, star_star]

theorem hs_herm_real (a : Index C) (B : Matrix C C ℂ)
    (hB : B.conjTranspose=B) :
    ((hs C (herm C a) B).re:ℂ)=hs C (herm C a) B := by
  have h := hs_hermitian_real C _ _ (herm_selfAdjoint C a) hB
  have hi := congrArg Complex.im h
  change -(hs C (herm C a) B).im=(hs C (herm C a) B).im at hi
  apply Complex.ext
  · simp
  · simp
    linarith

theorem herm_independent :
    LinearIndependent ℂ (herm C) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  have h := congrArg (hsL C (herm C a)) hsum
  rw [map_sum,map_zero] at h
  simp only [map_smul,smul_eq_mul,hsL_apply,hs_herm] at h
  rw [Finset.sum_eq_single a] at h
  · rw [if_pos rfl] at h
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  · intro b _ hb
    rw [if_neg (Ne.symm hb),mul_zero]
  · intro hn
    exact absurd ha hn

theorem herm_independent_real :
    LinearIndependent ℝ (herm C) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  let L := (hsL C (herm C a)).restrictScalars ℝ
  have h := congrArg L hsum
  rw [map_sum,map_zero] at h
  simp only [map_smul,L,LinearMap.restrictScalars_apply,hsL_apply,hs_herm,
    Complex.real_smul] at h
  rw [Finset.sum_eq_single a] at h
  · rw [if_pos rfl] at h
    have hz := (mul_eq_zero.mp h).resolve_right (show (Fintype.card C:ℂ)≠0 by exact_mod_cast Fintype.card_ne_zero)
    exact_mod_cast hz
  · intro b _ hb
    rw [if_neg (Ne.symm hb),mul_zero]
  · intro hn
    exact absurd ha hn

def hermSpan (S : Finset (Index C)) : Submodule ℂ (Matrix C C ℂ) :=
  Submodule.span ℂ (Set.range (fun a : S => herm C a.val))

def hermRealSpan (S : Finset (Index C)) : Submodule ℝ (Matrix C C ℂ) :=
  Submodule.span ℝ (Set.range (fun a : S => herm C a.val))

theorem hermSpan_eq_rangeOf (S : Finset (Index C)) :
    hermSpan C S = Submodule.span ℂ (rangeOf C S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have h := Submodule.subset_span (R:=ℂ) (Set.mem_range_self a : herm C a.val ∈
      Set.range (fun a : S => herm C a.val))
    have he : star (phase C a.val) • herm C a.val = weylT C a.val.1 a.val.2 := by
      rw [herm,smul_smul,phase_norm,one_smul]
    change weylT C a.val.1 a.val.2 ∈ hermSpan C S
    rw [← he]
    exact Submodule.smul_mem _ _ h

theorem herm_real_finrank (S : Finset (Index C)) :
    Module.finrank ℝ (hermRealSpan C S)=S.card := by
  unfold hermRealSpan
  exact (finrank_span_eq_card ((herm_independent_real C).comp
    (Subtype.val : S → Index C) Subtype.val_injective)).trans (Fintype.card_coe _)

theorem hermRealSpan_selfAdjoint (S : Finset (Index C)) (B : Matrix C C ℂ)
    (hB : B ∈ hermRealSpan C S) : B.conjTranspose=B := by
  unfold hermRealSpan at hB
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact herm_selfAdjoint C a.val
  | zero => simp
  | add x y hx hy ihx ihy => simp [Matrix.conjTranspose_add,ihx,ihy]
  | smul c x hx ih =>
    ext p q
    change star ((c:ℂ)*x q p) = (c:ℂ)*x p q
    have he := congrArg (fun M : Matrix C C ℂ => M p q) ih
    change star (x q p)=x p q at he
    rw [star_mul, he]
    simp [Complex.star_def, mul_comm]

/-- Exact missing Hermitian direction: every accessible Weyl coefficient
is zero, while the witness is a nonzero involution. -/
theorem missing_herm_direction (k : ℕ) (a : Index C) (ha : a ∉ adm C k) :
    herm C a ≠ 0 ∧ (herm C a).conjTranspose=herm C a ∧
    herm C a*herm C a=1 ∧
    ∀ B ∈ Submodule.span ℂ (compressedPaulis C k), hs C (herm C a) B=0 := by
  refine ⟨herm_nonzero C a,herm_selfAdjoint C a,herm_square C a,?_⟩
  intro B hB
  rw [span_compressedPaulis_eq,range_adm,← hermSpan_eq_rangeOf] at hB
  have hker : hermSpan C (adm C k) ≤ LinearMap.ker (hsL C (herm C a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change hs C (herm C a) (herm C b.val) = 0
    have hn : a ≠ b.val := fun h => ha (h.symm ▸ b.property)
    rw [hs_herm, if_neg hn]
  exact hker hB

theorem zero_admissible (k : ℕ) : (0,0) ∈ adm C k := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,∅,by simp,?_,0,?_,?_⟩
  · simp
  · simp
  · simp [lamOf]

theorem missing_herm_traceless (k : ℕ) (a : Index C) (ha : a ∉ adm C k) :
    Matrix.trace (herm C a)=0 := by
  have hne : (0,0) ≠ a := fun h => ha (h ▸ zero_admissible C k)
  have h := hs_herm C (0,0) a
  rw [if_neg hne,herm_zero] at h
  unfold hs at h
  simpa [Matrix.trace,Matrix.one_apply,ite_mul] using h

end
end Nightfall.GEv6.HermitianWeyl
