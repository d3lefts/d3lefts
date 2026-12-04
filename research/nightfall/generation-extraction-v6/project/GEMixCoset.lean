import GEMixTheorem

/-! Theorem 5.6, coset clause: `H₂(ε(W)) ≤ H₂(X mod C)`. Under a piece `σ` the coordinate
vector is `X = σ ⊙ (χ_{ℓ(a)}(s))_a`, uniform on a coset of the common code
`C = {(χ_{ℓ(a)}(s))_a}`. We encode the coset of `X` modulo `C` as the set of values `X` takes
under the piece (`cosetOf σ`), prove that it is a function of `X` alone (two pieces whose
cosets share a value have the same coset), prove that the decoded sign vector `ε(W)` is a
function of the coset (Lemma 5.3), and conclude by data processing. -/

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {W : Type} [Fintype W]

attribute [local instance] quotFintype

open Classical

/-- The coordinate vector `X` as booleans (`x_a = 1 ↔ true`). -/
noncomputable def Xfull (ℓ : ι → V) (σ : ι → ℝ) (s : AddChar V ℂ) : ι → Bool :=
  fun a => decide (coord ℓ σ s a = 1)

/-- The coset of `X` modulo the common code under the piece `σ`: the set of values of `X`. -/
noncomputable def cosetOf (ℓ : ι → V) (σ : ι → ℝ) : Finset (ι → Bool) :=
  Finset.univ.image (Xfull ℓ σ)

theorem Xfull_mem_coset (ℓ : ι → V) (σ : ι → ℝ) (s : AddChar V ℂ) :
    Xfull ℓ σ s ∈ cosetOf ℓ σ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ s)

theorem sign_mulC (s r : AddChar V ℂ) (x : V) : sign (mulC s r) x = sign s x * sign r x := by
  unfold sign
  show (s x * r x).re = (s x).re * (r x).re
  rcases char_sign (fun y => binary_add_self_zero y) s x with h | h <;>
  rcases char_sign (fun y => binary_add_self_zero y) r x with h' | h' <;>
  rw [h, h'] <;> simp

theorem sign_pm (s : AddChar V ℂ) (x : V) : sign s x = 1 ∨ sign s x = -1 := by
  unfold sign
  rcases char_sign (fun y => binary_add_self_zero y) s x with h | h <;> rw [h] <;> simp

theorem coord_eq_of_Xfull (ℓ : ι → V) (σ σ' : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (hσ' : ∀ a, σ' a * σ' a = 1) (s s' : AddChar V ℂ) (h : Xfull ℓ σ s = Xfull ℓ σ' s')
    (a : ι) : coord ℓ σ s a = coord ℓ σ' s' a := by
  have h1 := congrFun h a
  unfold Xfull at h1
  rw [← zr_decide (coord_pm ℓ σ hσ s a), ← zr_decide (coord_pm ℓ σ' hσ' s' a), h1]

/-- If two pieces' cosets share a value of `X`, the second piece is the first translated by a
codeword: `σ'_a = σ_a χ_{ℓ(a)}(u)` for one character `u`. -/
theorem translate_of_common (ℓ : ι → V) (σ σ' : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (hσ' : ∀ a, σ' a * σ' a = 1) (s s' : AddChar V ℂ) (h : Xfull ℓ σ s = Xfull ℓ σ' s') :
    ∀ a, σ' a = σ a * sign (mulC s s') (ℓ a) := by
  intro a
  have hc := coord_eq_of_Xfull ℓ σ σ' hσ hσ' s s' h a
  unfold coord at hc
  rw [sign_mulC]
  have hs' := sign_self_mul s' (ℓ a)
  calc σ' a = σ' a * (sign s' (ℓ a) * sign s' (ℓ a)) := by rw [hs', mul_one]
    _ = (σ' a * sign s' (ℓ a)) * sign s' (ℓ a) := by ring
    _ = (σ a * sign s (ℓ a)) * sign s' (ℓ a) := by rw [hc]
    _ = σ a * (sign s (ℓ a) * sign s' (ℓ a)) := by ring

theorem coset_sub_of_translate (ℓ : ι → V) (σ σ' : ι → ℝ) (u : AddChar V ℂ)
    (hu : ∀ a, σ' a = σ a * sign u (ℓ a)) : cosetOf ℓ σ' ⊆ cosetOf ℓ σ := by
  intro y hy
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨mulC u t, Finset.mem_univ _, ?_⟩
  funext a
  unfold Xfull coord
  rw [sign_mulC, hu a, mul_assoc]

/-- **`X mod C` is a function of `X`.** Two pieces whose cosets share a value have equal
cosets. -/
theorem coset_eq_of_mem (ℓ : ι → V) (σ σ' : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (hσ' : ∀ a, σ' a * σ' a = 1) (x : ι → Bool) (hx : x ∈ cosetOf ℓ σ)
    (hx' : x ∈ cosetOf ℓ σ') : cosetOf ℓ σ = cosetOf ℓ σ' := by
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hx
  obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hx'
  have h : Xfull ℓ σ s = Xfull ℓ σ' s' := by rw [hs, hs']
  apply Finset.Subset.antisymm
  · exact coset_sub_of_translate ℓ σ' σ (mulC s' s)
      (translate_of_common ℓ σ' σ hσ' hσ s' s h.symm)
  · exact coset_sub_of_translate ℓ σ σ' (mulC s s')
      (translate_of_common ℓ σ σ' hσ hσ' s s' h)

/-- **The decoded sign vector is a function of the coset** (Lemma 5.3). -/
theorem Zdec_of_coset (ℓ : ι → V) (S : Finset ι) (σ σ' : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (hσ' : ∀ a, σ' a * σ' a = 1) (h : cosetOf ℓ σ = cosetOf ℓ σ') :
    Zdec ℓ S σ = Zdec ℓ S σ' := by
  have hmem : Xfull ℓ σ' 1 ∈ cosetOf ℓ σ := by rw [h]; exact Xfull_mem_coset ℓ σ' 1
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
  have hσ'1 : ∀ a, σ' a = coord ℓ σ s a := by
    intro a
    have := coord_eq_of_Xfull ℓ σ σ' hσ hσ' s 1 hs a
    rw [this]
    unfold coord sign
    simp
  have heps : ∀ a, eps ℓ S σ' a = eps ℓ S σ a := by
    intro a
    unfold eps
    simp only [hσ'1]
    exact sign_decoding ℓ σ s a (repOf ℓ S a) (decSet ℓ S a) (decSet_spec ℓ S a).2
  funext a
  unfold Zdec
  rw [heps a]

/-- Law of `X mod C` over pieces. -/
noncomputable def cosetLaw (ℓ : ι → V) (p : W → ℝ) (σ : W → ι → ℝ) (K : Finset (ι → Bool)) :
    ℝ :=
  ∑ w, p w * (if cosetOf ℓ (σ w) = K then 1 else 0)

/-- **`H₂(ε(W)) ≤ H₂(X mod C)`** (in nats; divide by `ln 2`). -/
theorem eps_entropy_le_coset (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (σ : W → ι → ℝ) (hσ : ∀ w a, σ w a * σ w a = 1) :
    entropy (fun z : ι → Bool => ∑ w, p w * (if Zdec ℓ S (σ w) = z then 1 else 0)) ≤
      entropy (cosetLaw ℓ p σ) := by
  let g : Finset (ι → Bool) → (ι → Bool) := fun K =>
    if hK : ∃ w, cosetOf ℓ (σ w) = K then Zdec ℓ S (σ (Classical.choose hK)) else fun _ => false
  have hg : ∀ w, g (cosetOf ℓ (σ w)) = Zdec ℓ S (σ w) := by
    intro w
    have hK : ∃ w', cosetOf ℓ (σ w') = cosetOf ℓ (σ w) := ⟨w, rfl⟩
    simp only [g, dif_pos hK]
    exact Zdec_of_coset ℓ S _ _ (hσ _) (hσ w) (Classical.choose_spec hK)
  have hlaw : (fun z : ι → Bool => ∑ w, p w * (if Zdec ℓ S (σ w) = z then 1 else 0)) =
      sliceMass g (cosetLaw ℓ p σ) := by
    funext z
    unfold sliceMass cosetLaw
    have hK : ∀ K, (if g K = z then ∑ w, p w * (if cosetOf ℓ (σ w) = K then (1 : ℝ) else 0)
        else 0) = ∑ w, (if g K = z then p w * (if cosetOf ℓ (σ w) = K then 1 else 0) else 0) := by
      intro K
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun K _ => hK K), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_eq_single (cosetOf ℓ (σ w))]
    · rw [hg w]
      by_cases hz : Zdec ℓ S (σ w) = z <;> simp [hz]
    · intro K _ hK'
      simp [Ne.symm hK']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlaw]
  apply deterministic_entropy_drop
  intro K
  unfold cosetLaw
  apply Finset.sum_nonneg; intro w _
  apply mul_nonneg (hp w)
  split_ifs <;> norm_num

/-- **Theorem 5.6, second form of the read bound.** `B = H₂(ε(W)) ≤ H₂(X mod C)`, so
`2k ≤ 4 H₂(X mod C)/η + 2`. -/
theorem budget_le_coset (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hp1 : ∑ w, p w = 1) (σ : W → ι → ℝ) (hσ : ∀ w a, σ w a * σ w a = 1) :
    Hm (fun z => ∑ x, nuX ℓ S p σ x z) / Real.log 2 ≤
      entropy (cosetLaw ℓ p σ) / Real.log 2 := by
  rw [budget_eq_entropy ℓ S p hp1 σ]
  exact div_le_div_of_nonneg_right (eps_entropy_le_coset ℓ S p hp σ hσ)
    (Real.log_pos (by norm_num)).le

end Nightfall.GEv6.Mix
