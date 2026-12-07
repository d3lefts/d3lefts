import GEMixUniformReads

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype W]

def maskedReadMass (S : Finset ι) (x : ι → Bool) : ℝ :=
  if ∀ j, j ∉ S → x j = false then 1 / (2 : ℝ) ^ S.card else 0

def decodedSignLaw (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (σ : W → ι → ℝ)
    (z : ι → Bool) : ℝ := ∑ w, if Zdec ℓ S (σ w) = z then p w else 0

theorem read_mask_exact (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (s : AddChar V ℂ) (x : ι → Bool) :
    Xread ℓ S σ s = x ↔
      (∀ j, j ∉ S → x j = false) ∧ (∀ j ∈ S, coord ℓ σ s j = zr (x j)) := by
  have hsign (j : ι) :
      zr (decide (coord ℓ σ s j = 1)) = coord ℓ σ s j :=
    zr_decide (coord_pm ℓ σ hσ s j)
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · intro j hj
      have h := congrFun he j
      simpa [Xread,hj] using h.symm
    · intro j hj
      have h := congrArg zr (congrFun he j)
      simpa [Xread,hj,hsign j] using h
  · intro ⟨hm,hx⟩
    funext j
    by_cases hj : j ∈ S
    · simp only [Xread, if_pos hj]
      rw [hx j hj]
      cases x j <;> norm_num [zr]
    · simpa [Xread,hj] using (hm j hj).symm

theorem masked_read_piece_mass (ℓ : ι → V) (S : Finset ι) (σ : W → ι → ℝ)
    (hσ : ∀ w a, σ w a * σ w a = 1)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0)
    (p : W → ℝ) (w : W) (x : ι → Bool) :
    (∑ s : AddChar V ℂ,
      if Xread ℓ S (σ w) s = x then
        p w / (Fintype.card (AddChar V ℂ) : ℝ) else 0) = maskedReadMass S x * p w := by
  have hN : (Fintype.card (AddChar V ℂ) : ℝ) = Fintype.card V := by
    have h := uniform_piece_read ℓ (∅ : Finset ι) (σ w) (hσ w)
      (by
        intro T hT hne
        obtain ⟨j,hj⟩ := hne
        have habs : j ∈ (∅ : Finset ι) := hT hj
        simp at habs) (fun _ => false)
    have h' : (Fintype.card (AddChar V ℂ) : ℝ) / (Fintype.card V : ℝ) = 1 := by
      simpa using h
    exact ((div_eq_iff (by positivity)).mp h').trans (one_mul _)
  simp_rw [read_mask_exact ℓ S (σ w) (hσ w)]
  unfold maskedReadMass
  by_cases hm : ∀ j, j ∉ S → x j = false
  · simp only [and_iff_right hm, if_pos hm, hN]
    rw [stage1_read_independent ℓ S σ hσ hind p w x]
    ring
  · have hn (s : AddChar V ℂ) : ¬ ((∀ j, j ∉ S → x j = false) ∧
        ∀ j ∈ S, coord ℓ (σ w) s j = zr (x j)) := fun h => hm h.1
    simp only [if_neg hm, if_neg (hn _), Finset.sum_const_zero, zero_mul]

theorem actual_decoded_joint_factorization (ℓ : ι → V) (S : Finset ι) (σ : W → ι → ℝ)
    (hσ : ∀ w a, σ w a * σ w a = 1)
    (hind : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∑ j ∈ T, ℓ j ≠ 0)
    (p : W → ℝ) (x z : ι → Bool) :
    nuX ℓ S p σ x z = maskedReadMass S x * decodedSignLaw ℓ S p σ z := by
  unfold nuX decodedSignLaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : Zdec ℓ S (σ w) = z
  · simp only [hw, if_true]
    calc
      _ = ∑ s : AddChar V ℂ, if Xread ℓ S (σ w) s = x then
          p w / (Fintype.card (AddChar V ℂ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp
      _ = _ := masked_read_piece_mass ℓ S σ hσ hind p w x
  · simp [hw]

end
end Nightfall.GEv6.Mix
