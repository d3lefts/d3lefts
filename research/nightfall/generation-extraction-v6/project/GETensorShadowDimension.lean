import GETensorShadowAnnihilator

/-! Bit normalization and the complementary upper/lower certificates of §11.1. -/
namespace Nightfall.GEv6.TensorAxis
open Finset

noncomputable local instance (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L)) : Fintype H :=
  Fintype.ofFinite H

theorem binary_finrank_log_card (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    [Module.Finite (ZMod 2) A] [Fintype A] :
    Real.log (Fintype.card A : ℝ) = (Module.finrank (ZMod 2) A : ℝ) * Real.log 2 := by
  classical
  let e : A ≃ (Fin (Module.finrank (ZMod 2) A) → ZMod 2) :=
    (((Module.finBasis (ZMod 2) A).repr).trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _)).toEquiv
  have he : Fintype.card A = 2 ^ Module.finrank (ZMod 2) A := by
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [he,Nat.cast_pow]
  simpa using Real.log_pow (2 : ℝ) (Module.finrank (ZMod 2) A)

noncomputable def axisShadowBits (L k : ℕ) (u : SecretAt L → ℝ) : ℝ :=
  sInf (axisAmbientValues L k u) / Real.log 2

theorem axis_shadow_bits_upper_of_avoiding_space (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) (H : Submodule (ZMod 2) (SecretAt (L+1)))
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall (L+1) k f) :
    axisShadowBits (L+1) k u ≤
      (Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) - (Module.finrank (ZMod 2) H : ℝ) := by
  have h := axis_annihilator_ambient_feasible L k hk u a hu hu1 H ha
  have hl := axis_uniform_ambient_half_radius_lower L k hk u a hu hu1
  have hb := csInf_le ⟨_,hl⟩ h
  unfold axisShadowBits
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  simpa only [binary_finrank_log_card,sub_mul] using hb

theorem axis_shadow_bits_lower_of_tested_space (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) (J : Submodule (ZMod 2) (SecretAt (L+1)))
    (hj : ∀ f ∈ J, InTensorRankBall (L+1) k f) :
    (Module.finrank (ZMod 2) J : ℝ) ≤ axisShadowBits (L+1) k u := by
  classical
  let S : Finset (SecretAt (L+1)) := (Finset.univ : Finset J).image Subtype.val
  have hn : S.Nonempty := ⟨0,Finset.mem_image.mpr ⟨(0 : J),Finset.mem_univ _,rfl⟩⟩
  have hs : S.card = Fintype.card J := by
    unfold S
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
  have hc : ∀ f ∈ S, ∀ g ∈ S, InTensorRankBall (L+1) k (f+g) := by
    intro f hf g hg
    obtain ⟨f',_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨g',_,rfl⟩ := Finset.mem_image.mp hg
    exact hj _ (J.add_mem f'.prop g'.prop)
  obtain ⟨v,hv,_⟩ := axis_uniform_ambient_sparse_upper L k hk u a hu hu1
  have hl (z : ℝ) (hz : z ∈ axisAmbientValues (L+1) k u) : Real.log (S.card : ℝ) ≤ z := by
    rw [axis_uniform_value_sets L k hk u a hu hu1] at hz
    exact axis_zero_moment_clique_lower _ _ z hz S hn hc
  have hb := le_csInf ⟨v,hv⟩ hl
  unfold axisShadowBits
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  simpa only [hs,binary_finrank_log_card] using hb

theorem axis_shadow_bits_exact_of_complementary_spaces (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1) (J H : Submodule (ZMod 2) (SecretAt (L+1)))
    (hj : ∀ f ∈ J, InTensorRankBall (L+1) k f)
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall (L+1) k f)
    (hd : Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) H =
      Module.finrank (ZMod 2) (SecretAt (L+1))) :
    axisShadowBits (L+1) k u = Module.finrank (ZMod 2) J := by
  have hl := axis_shadow_bits_lower_of_tested_space L k hk u a hu hu1 J hj
  have hu' := axis_shadow_bits_upper_of_avoiding_space L k hk u a hu hu1 H ha
  have hd' : (Module.finrank (ZMod 2) J : ℝ) + (Module.finrank (ZMod 2) H : ℝ) =
      (Module.finrank (ZMod 2) (SecretAt (L+1)) : ℝ) := by exact_mod_cast hd
  linarith

end Nightfall.GEv6.TensorAxis
