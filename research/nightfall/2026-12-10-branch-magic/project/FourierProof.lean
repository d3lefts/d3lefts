import FourierStatements

namespace BranchMagic

open Finset
open Nightfall.StructuralInformation.T2UniformParseval

private theorem complex_char_orthog {Q : Type} [AddCommGroup Q]
    [Fintype Q] [DecidableEq Q] (h₂ : ∀ a : Q,a+a=0) (a b : Q) :
    (∑ s : AddChar Q ℂ, s a * s b) =
      if a=b then (Fintype.card Q : ℂ) else 0 := by
  classical
  have hz : a+b=0 ↔ a=b := by
    constructor
    · intro h
      calc
        a = a+(b+b) := by rw [h₂,add_zero]
        _ = (a+b)+b := by rw [add_assoc]
        _ = b := by rw [h,zero_add]
    · rintro rfl
      exact h₂ a
  calc
    _ = ∑ s : AddChar Q ℂ, s (a+b) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [s.map_add_eq_mul]
    _ = _ := by
      rw [AddChar.sum_apply_eq_ite]
      by_cases hab : a = b
      · simp only [if_pos hab, if_pos (hz.mpr hab)]
      · have hh : a+b ≠ 0 := fun h => hab (hz.mp h)
        simp only [if_neg hh, if_neg hab]

theorem quotient_fourier : quotientFourier := by
  classical
  intro X Q instX instDX instQ instF instD q f h₂
  constructor
  · intro h a
    have he :
        (∑ s : AddChar Q ℂ, s a * (∑ x : X, s (q x)*f x)) =
        (Fintype.card Q : ℂ) * (∑ x ∈ Finset.univ.filter (fun x => q x=a), f x) := by
      calc
        _ = ∑ s : AddChar Q ℂ, ∑ x : X, (s (q x)*s a)*f x := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = ∑ x : X, ∑ s : AddChar Q ℂ, (s (q x)*s a)*f x :=
          Finset.sum_comm
        _ = ∑ x : X, (∑ s : AddChar Q ℂ, s (q x)*s a)*f x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
        _ = _ := by
          simp_rw [complex_char_orthog h₂]
          rw [Finset.mul_sum,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : q x=a <;> simp [hx]
    simp only [h,mul_zero,Finset.sum_const_zero] at he
    have hc : (Fintype.card Q : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  · intro h s
    have he :
        (∑ x : X, s (q x)*f x) =
        ∑ a : Q, s a * (∑ x ∈ Finset.univ.filter (fun x => q x=a), f x) := by
      symm
      simp_rw [Finset.sum_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (q x)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    rw [he]
    simp [h]

theorem forced_pair_fourier : forcedPairFourier := by
  classical
  intro X Q instX instDX instQ instF instD q v f h₂ hsurj hv hf
  rw [quotient_fourier X Q q f h₂]
  have hpair (x : X) :
      (Finset.univ.filter (fun z => q z=q x) : Finset X) = {x,v x} := by
    ext z
    simp [hf]
  have hsum (x : X) :
      (∑ z ∈ Finset.univ.filter (fun z => q z=q x), f z) = f x+f (v x) := by
    rw [hpair,Finset.sum_pair (Ne.symm (hv x))]
  constructor
  · intro h x
    rw [← hsum x]
    exact h (q x)
  · intro h a
    obtain ⟨x,rfl⟩ := hsurj a
    rw [hsum]
    exact h x

theorem centered_parseval : centeredParseval := by
  classical
  intro G instG instF instD h₂ c
  have he (s : AddChar G ℂ) :
      polynomial Finset.univ c s - c 0 = polynomial (Finset.univ.erase 0) c s := by
    unfold polynomial
    have hs := Finset.sum_erase_add (Finset.univ : Finset G)
      (fun x => c x * sign s x) (Finset.mem_univ (0:G))
    have hz : sign s 0 = 1 := by simp [sign,s.map_zero_eq_one]
    rw [hz,mul_one] at hs
    linarith
  simp_rw [he]
  exact uniform_parseval h₂ (Finset.univ.erase 0) c

end BranchMagic
