import GEMixCoset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι W : Type} [Fintype ι] [DecidableEq ι]

theorem character_mean_delta (v : V) :
    (∑ s : AddChar V ℂ, sign s v) / (Fintype.card V : ℝ) =
      if v = 0 then 1 else 0 := by
  have h := polynomial_mean (fun y : V => binary_add_self_zero y)
    (fun z : V => if z = v then (1 : ℝ) else 0)
  have hp : ∀ s : AddChar V ℂ,
      polynomial univ (fun z : V => if z = v then (1 : ℝ) else 0) s = sign s v := by
    intro s
    unfold polynomial
    simp
  simp only [hp] at h
  rw [h]
  by_cases h0 : v = 0
  · rw [if_pos h0.symm, if_pos h0]
  · rw [if_neg (Ne.symm h0), if_neg h0]

/-- The exact transcript probability for one translated piece. The condition on
nonempty subsets is linear independence over the binary field. The weights of
the pieces play no role. -/
theorem uniform_piece_read (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0)
    (x : ι → Bool) :
    ((∑ s : AddChar V ℂ,
      if ∀ j ∈ S, coord ℓ σ s j = zr (x j) then (1 : ℝ) else 0) /
      (Fintype.card V : ℝ)) = 1 / (2 : ℝ) ^ S.card := by
  let c : ι → ℝ := fun j => zr (x j) * σ j
  have hpoint (s : AddChar V ℂ) (j : ι) :
      1 + c j * sign s (ℓ j) = if coord ℓ σ s j = zr (x j) then 2 else 0 := by
    rcases pm_one_of_sq (hσ j) with hs | hs <;>
      rcases sign_pm s (ℓ j) with hc | hc <;>
      cases hx : x j <;> norm_num [c, coord, zr, hs, hc, hx]
  have hexpand (s : AddChar V ℂ) :
      (2 : ℝ) ^ S.card *
        (if ∀ j ∈ S, coord ℓ σ s j = zr (x j) then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (∏ j ∈ T, c j) * sign s (∑ j ∈ T, ℓ j) := by
    have hh : (∏ j ∈ S, (1 + c j * sign s (ℓ j))) =
        ∑ T ∈ S.powerset, (∏ j ∈ T, c j) * sign s (∑ j ∈ T, ℓ j) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.prod_mul_distrib, prod_sign]
    rw [← hh]
    simp_rw [hpoint]
    by_cases he : ∀ j ∈ S, coord ℓ σ s j = zr (x j)
    · rw [if_pos he, mul_one]
      rw [Finset.prod_congr rfl (fun j hj => if_pos (he j hj))]
      simp
    · rw [if_neg he, mul_zero]
      push_neg at he
      obtain ⟨j, hj, hne⟩ := he
      exact (Finset.prod_eq_zero hj (if_neg hne)).symm
  have hsum :
      (2 : ℝ) ^ S.card * ((∑ s : AddChar V ℂ,
        if ∀ j ∈ S, coord ℓ σ s j = zr (x j) then (1 : ℝ) else 0) /
        (Fintype.card V : ℝ)) = 1 := by
    rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm, Finset.sum_div]
    simp_rw [← Finset.mul_sum, mul_div_assoc, character_mean_delta]
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro T hT hne
      simp [hind T (Finset.mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne)]
    · simp
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hsum)

/-- The actual joint mass factorizes into the unchanged piece prior and the
uniform transcript mass. This includes zero-prior pieces. -/
theorem stage1_read_independent (ℓ : ι → V) (S : Finset ι) (σ : W → ι → ℝ)
    (hσ : ∀ w a, σ w a * σ w a = 1)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0)
    (p : W → ℝ) (w : W) (x : ι → Bool) :
    (∑ s : AddChar V ℂ,
      if ∀ j ∈ S, coord ℓ (σ w) s j = zr (x j) then
        p w / (Fintype.card V : ℝ) else 0) = p w / (2 : ℝ) ^ S.card := by
  calc
    _ = p w * ((∑ s : AddChar V ℂ,
      if ∀ j ∈ S, coord ℓ (σ w) s j = zr (x j) then (1 : ℝ) else 0) /
        (Fintype.card V : ℝ)) := by
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp
    _ = _ := by rw [uniform_piece_read ℓ S (σ w) (hσ w) hind x]; ring

end
end Nightfall.GEv6.Mix
