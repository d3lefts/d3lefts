import GETensorShadowClique

/-! Uniform annihilator laws for an actual binary tensor-frequency subspace. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

noncomputable local instance (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L)) : Fintype H :=
  Fintype.ofFinite H

private theorem two_add_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem axis_frequency_pair_symm (L : ℕ) (f x : SecretAt L) :
    axisFrequency L f x = axisFrequency L x f := by
  change CharacterMarginals.sgn (∑ y, x y * f y) =
    CharacterMarginals.sgn (∑ y, f y * x y)
  congr 1
  exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)

noncomputable def axisAnnihilatorLaw (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L))
    (x : SecretAt L) : ℝ :=
  (∑ f : H, sign (axisFrequency L f.val) x) / (Fintype.card (SecretAt L) : ℝ)

theorem axis_annihilator_atom (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L))
    (x : SecretAt L) :
    axisAnnihilatorLaw L H x =
      if (∀ f : H, axisFrequency L f.val x = 1) then
        (Fintype.card H : ℝ) / (Fintype.card (SecretAt L) : ℝ) else 0 := by
  classical
  let c : AddChar H ℂ := pullbackBinaryCharacter H.subtype.toAddMonoidHom (axisFrequency L x)
  have hc (f : H) : c f = axisFrequency L f.val x := by
    change axisFrequency L x f.val = axisFrequency L f.val x
    exact axis_frequency_pair_symm L x f.val
  unfold axisAnnihilatorLaw
  by_cases h : ∀ f : H, axisFrequency L f.val x = 1
  · rw [if_pos h]
    simp [sign, h]
  · rw [if_neg h]
    have hc1 : c ≠ 1 := by
      intro e
      apply h
      intro f
      rw [← hc f,e]
      simp
    have hsum : (∑ f : H, sign (axisFrequency L f.val) x) = ∑ f : H, sign c f :=
      Finset.sum_congr rfl (fun f _ => by simp only [sign,hc f])
    rw [hsum,shadow_nontrivial_sign_sum_zero two_add_zero c hc1,zero_div]

theorem axis_annihilator_walsh (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L))
    (g : SecretAt L) :
    walshReal (axisAnnihilatorLaw L H) (axisFrequency L g) = @ite ℝ (g ∈ H) (Classical.propDecidable _) 1 0 := by
  classical
  let N : ℝ := Fintype.card (SecretAt L)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hm (f : H) :
      (∑ x : SecretAt L, sign (axisFrequency L f.val) x * sign (axisFrequency L g) x) =
        if f.val = g then N else 0 := by
    simp_rw [← binary_character_sign_product (V := SecretAt L) two_add_zero]
    by_cases h : f.val = g
    · have hh : f.val + g = 0 := by rw [h]; exact two_add_zero g
      rw [if_pos h,← axis_frequency_add L,hh,axis_frequency_zero]
      simp [sign,N]
    · exact (shadow_nontrivial_sign_sum_zero two_add_zero _
        (binary_character_product_ne_one two_add_zero _ _
          (fun e => h (axis_frequency_injective L e)))).trans (if_neg h).symm
  unfold walshReal axisAnnihilatorLaw
  change (∑ x, ((∑ f : H, sign (axisFrequency L f.val) x) / N) *
    sign (axisFrequency L g) x) = _
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hm]
  by_cases hg : g ∈ H
  · rw [if_pos hg, Finset.sum_eq_single (⟨g,hg⟩ : H)]
    · simp [hN]
    · intro f _ hne
      have hf : f.val ≠ g := fun e => hne (Subtype.ext e)
      simp [hf]
    · simp
  · rw [if_neg hg]
    have hval (f : H) : f.val ≠ g := fun e => hg (e ▸ f.prop)
    simp [hval]

theorem axis_annihilator_probability (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L)) :
    (∀ x, 0 ≤ axisAnnihilatorLaw L H x) ∧ (∑ x, axisAnnihilatorLaw L H x) = 1 := by
  classical
  constructor
  · intro x
    rw [axis_annihilator_atom]
    split <;> positivity
  · have h := axis_annihilator_walsh L H (0 : SecretAt L)
    rwa [if_pos H.zero_mem,axis_frequency_zero,walsh_at_trivial _ 1 (fun x => by simp [sign])] at h

theorem axis_annihilator_entropy (L : ℕ) (H : Submodule (ZMod 2) (SecretAt L)) :
    entropy (axisAnnihilatorLaw L H) =
      Real.log (Fintype.card (SecretAt L) : ℝ) - Real.log (Fintype.card H : ℝ) := by
  classical
  let M : ℝ := Fintype.card H
  let N : ℝ := Fintype.card (SecretAt L)
  have hm : 0 < M := by dsimp [M]; positivity
  have hn : 0 < N := by dsimp [N]; positivity
  have he (x : SecretAt L) : Real.negMulLog (axisAnnihilatorLaw L H x) =
      axisAnnihilatorLaw L H x * (Real.log N - Real.log M) := by
    rw [axis_annihilator_atom]
    split
    · change Real.negMulLog (M/N) = (M/N)*(Real.log N-Real.log M)
      unfold Real.negMulLog
      rw [Real.log_div hm.ne' hn.ne']
      ring
    · simp
  unfold entropy
  simp_rw [he]
  rw [← Finset.sum_mul, (axis_annihilator_probability L H).2,one_mul]

theorem axis_annihilator_ambient_feasible (L k : ℕ) (hk : 3 ≤ k)
    (u : SecretAt (L+1) → ℝ) (a : ℝ) (hu : ∀ x, u x = a)
    (hu1 : ∑ x, u x = 1)
    (H : Submodule (ZMod 2) (SecretAt (L+1)))
    (ha : ∀ f ∈ H, f ≠ 0 → ¬ InTensorRankBall (L+1) k f) :
    Real.log (Fintype.card (SecretAt (L+1)) : ℝ) - Real.log (Fintype.card H : ℝ) ∈
      axisAmbientValues (L+1) k u := by
  classical
  rw [axis_uniform_value_sets L k hk u a hu hu1]
  obtain ⟨hn,ht⟩ := axis_annihilator_probability (L+1) H
  refine ⟨axisAnnihilatorLaw (L+1) H,hn,ht,?_,axis_annihilator_entropy (L+1) H⟩
  intro f hf hne
  rw [axis_annihilator_walsh,if_neg (fun he => ha f he hne hf)]

end Nightfall.GEv6.TensorAxis
