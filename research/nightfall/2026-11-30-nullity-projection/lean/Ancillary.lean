import FinalEndpoints
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem cheb_two_upper (d : ℕ) :
    (Polynomial.Chebyshev.T ℝ d).eval 2≤(2+Real.sqrt 3)^d := by
  let t := Real.arcosh 2
  have ht : 0≤t := Real.arcosh_nonneg _
  have he : Real.exp t=2+Real.sqrt 3 := by
    dsimp [t]
    rw [Real.exp_arcosh (by norm_num)]
    norm_num
  rw [← Real.cosh_arcosh (by norm_num : (1:ℝ)≤2),
    Polynomial.Chebyshev.T_real_cosh]
  push_cast
  change Real.cosh ((d:ℝ)*t)≤_
  rw [Real.cosh_eq,← Real.exp_nat_mul,he]
  have hn : Real.exp (-((d:ℝ)*t))≤Real.exp ((d:ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg d) ht]
  rw [Real.exp_nat_mul,he] at hn
  linarith

/-- Explicit degree-only exponential-square norm bound, sufficient for
the exp(O(d²)) statement in §3.3. -/
theorem W_exp_square (d : ℕ) : W d≤(12:ℝ)^(d*d) := by
  by_cases hd : d=0
  · simp [hd,W]
  have hdp : 1≤d := by omega
  have hc : (Polynomial.Chebyshev.T ℝ d).eval 2≤(4:ℝ)^d := by
    apply (cheb_two_upper d).trans
    apply pow_le_pow_left₀ (by positivity)
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith [Real.sqrt_nonneg 3]
  have hp : (1:ℝ)≤4^d := one_le_pow₀ (by norm_num)
  have hfactor (j : ℕ) : 1+2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^(j+1)-1)≤(12:ℝ)^d := by
    have hden : 1≤(2:ℝ)^(j+1)-1 := by
      rw [pow_succ]
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)]
    have hT := cheb_two_ge_one d
    have hdiv : 2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^(j+1)-1)≤2*4^d := by
      apply (div_le_iff₀ (by linarith : 0<(2:ℝ)^(j+1)-1)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hden) (show 0≤(4:ℝ)^d by positivity)]
    have h3 : (3:ℝ)≤3^d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hdp
    calc
      _ ≤ 3*4^d := by linarith
      _ ≤ 3^d*4^d := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  unfold W
  calc
    _ ≤ ∏ _ ∈ range d,(12:ℝ)^d := by
      apply Finset.prod_le_prod
      · intro j _
        have hT := cheb_two_ge_one d
        have hden := pow_den_pos (j+1) (Nat.succ_pos _)
        positivity
      · intro j _
        exact hfactor j
    _ = _ := by rw [Finset.prod_const,Finset.card_range,← pow_mul]

theorem circuit_rank_exact (a : I→V) (S : Finset I)
    (hS : Nightfall.StructuralInformation.TensorMinimalZeroCircuit.IsMinimalZeroCircuit a S) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i:S=>a i.val)))+1=S.card := by
  classical
  obtain ⟨i,hi⟩ := hS.1
  let R := S.erase i
  have hproper : R⊂S := Finset.erase_ssubset hi
  have hprim : primitive a R := (primitive_iff_no_zero a R).2
    (fun T hT hn=>hS.2.2 T (hT.trans_ssubset hproper) hn)
  have hli := (primitive_iff_independent a R).mp hprim
  let spanR := Submodule.span (ZMod 2) (Set.range (fun j:R=>a j.val))
  have ha : a i∈spanR := by
    have hs := Finset.sum_erase_add (s:=S) (f:=a) hi
    rw [hS.2.1] at hs
    have hz : a i=∑ j∈R,a j := by
      calc
        a i = a i+((∑ j∈R,a j)+(∑ j∈R,a j)) := by rw [two_add_zero,add_zero]
        _ = _ := by rw [←add_assoc,add_comm (a i) (∑ j∈R,a j),hs,zero_add]
    rw [hz]
    exact Submodule.sum_mem _ (fun j hj=>Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  have hspan : Submodule.span (ZMod 2) (Set.range (fun j:S=>a j.val))=spanR := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : j.val=i
      · simpa [hj] using ha
      · exact Submodule.subset_span ⟨⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩,rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨⟨j.val,Finset.erase_subset _ _ j.property⟩,rfl⟩
  rw [hspan,show spanR=Submodule.span (ZMod 2) (Set.range (fun j:R=>a j.val)) from rfl,
    finrank_span_eq_card hli,Fintype.card_coe]
  exact Finset.card_erase_add_one hi

/-- On-code transcript compression: agreement on any spanning subset
implies agreement on all selected labels. No assertion about off-code signs. -/
theorem span_reads_determine (a : I→V) (A B : Finset I)
    (hspan : Submodule.span (ZMod 2) (Set.range (fun i:A=>a i.val))≤
      Submodule.span (ZMod 2) (Set.range (fun i:B=>a i.val)))
    (s t : Secret V) (h : ∀ i∈B,source a s i=source a t i) :
    ∀ i∈A,source a s i=source a t i := by
  have hb : Submodule.span (ZMod 2) (Set.range (fun i:B=>a i.val))≤LinearMap.ker (s-t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := h i.val i.property
    unfold source character at he
    rw [LinearMap.mem_ker,LinearMap.sub_apply]
    rcases bit_cases (s (a i.val)) with hs|hs <;>
      rcases bit_cases (t (a i.val)) with ht|ht <;> simp_all
  intro i hi
  have hm := hb (hspan (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at hm
  simp [source,character,hm]

end
end Nightfall.BinaryCharacterV1
