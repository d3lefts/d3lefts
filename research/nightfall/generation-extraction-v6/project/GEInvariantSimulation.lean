import GEInvariantCoset
import GECodeCosetTransport

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
attribute [local instance] quotFintype
noncomputable section
variable {n : ℕ}

def wordSign (x : Word n) (i : Fin n) : ℝ := (sgn (x i)).re

theorem wordSign_sq (x : Word n) (i : Fin n) : wordSign x i * wordSign x i = 1 := by
  unfold wordSign sgn
  split_ifs <;> norm_num

theorem sign_shift_coordinate (C : Submodule (ZMod 2) (Word n)) (x : Word n) (c : C)
    (i : Fin n) : coord (WeylRank.ell C) (wordSign x) (codeEval C c) i = wordSign (x + c.val) i := by
  rw [translated_code_coordinate]
  change (sgn (x i)).re * (sgn (c.val i)).re = (sgn (x i + c.val i)).re
  rw [sgn_add]
  unfold sgn
  split_ifs <;> norm_num

theorem invariant_simulator_law (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hi : ∀ x (c : C), p (x + c.val) = p x) (f : (Fin n → ℝ) → ℝ) :
    (∑ x, p x * ((∑ χ, f (coord (WeylRank.ell C) (wordSign x) χ)) /
      Fintype.card (AddChar (Module.Dual (ZMod 2) C) ℂ))) =
      ∑ x, p x * f (wordSign x) := by
  have hx (x : Word n) (c : C) :
      coord (WeylRank.ell C) (wordSign x) (codeEval C c) = wordSign (x+c.val) :=
    funext (sign_shift_coordinate C x c)
  calc
    _ = ∑ x, p x * ((∑ c : C, f (wordSign (x+c.val))) / Fintype.card C) := by
      apply sum_congr rfl
      intro x _
      rw [← uniform_code_average C (fun χ => f (coord (WeylRank.ell C) (wordSign x) χ))]
      simp_rw [hx]
    _ = _ := invariant_uniform_code_average C p hi (fun x => f (wordSign x))

set_option maxHeartbeats 1600000 in
theorem invariant_simulator_budget [Nonempty (Fin n)] (C : Submodule (ZMod 2) (Word n))
    (pw : Fin n → ℝ) (hw : ∀ a, 0 ≤ pw a) (hw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) :
    let ℓ := WeylRank.ell C
    ∃ S : Finset (Fin n), ∀ (Kh : Fin n → Fin n → ℂ), IsEffect Kh →
      ∀ (p : Word n → ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      let B := Hm (fun z => ∑ x, nuX ℓ S p wordSign x z) / Real.log 2
      let k := kOf B η
      mse ℓ pw Kh p wordSign (estimator ℓ S pw Kh p wordSign k) ≤ 2 * η ∧
      (S.card : ℝ) + 2 * k ≤ min (Module.finrank (ZMod 2) C : ℝ)
        (Real.log ((n : ℝ)+1) / (2 * η * Real.log 2)) +
        4 * (entropy (cosetLaw ℓ p wordSign) / Real.log 2) / η + 2 := by
  let ℓ := WeylRank.ell C
  obtain ⟨S,_,hr,he,hs⟩ := actual_code_mix (W := Word n) C pw hw hw1 η hη
  refine ⟨S,fun Kh hK p hp hp1 => ?_⟩
  obtain ⟨hm,hk,_⟩ := hs Kh hK p hp hp1 wordSign wordSign_sq
  refine ⟨hm,?_⟩
  have hdrop : entropy (pushV ℓ pw) ≤ entropy pw := deterministic_entropy_drop ℓ pw hw
  have hsupp : (univ.filter (fun a => 0 < pw a)).Nonempty := by
    by_contra hn
    have hz (a : Fin n) : pw a = 0 := le_antisymm (le_of_not_gt (fun ha =>
      hn ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)) (hw a)
    simp [hz] at hw1
  have hcard : (((univ.filter (fun a => 0 < pw a)).card : ℕ) : ℝ) ≤ (n:ℝ)+1 := by
    have h := card_le_univ (univ.filter (fun a => 0 < pw a))
    simp only [Fintype.card_fin] at h
    exact_mod_cast (by omega : (univ.filter (fun a => 0 < pw a)).card ≤ n+1)
  have hl := (ParallelOptimum.entropy_support_le pw hw hw1).trans
    (Real.log_le_log (by exact_mod_cast (card_pos.mpr hsupp)) hcard)
  have hb := budget_le_coset ℓ S p hp hp1 wordSign wordSign_sq
  have hden : 0 ≤ 2 * η * Real.log 2 := mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  have hS := le_min (show (S.card : ℝ) ≤ Module.finrank (ZMod 2) C by exact_mod_cast hr)
    (he.trans (div_le_div_of_nonneg_right (hdrop.trans hl) hden))
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) hη.le
  exact (add_le_add hS (hk.trans (add_le_add_right h2 2))).trans_eq (by ring)

end
end Nightfall.GEv6.Mix
