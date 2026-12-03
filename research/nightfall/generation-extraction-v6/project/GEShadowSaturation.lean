import GERobustCharacterShadow

/-! Exact maximal-entropy saturation in the hidden Fourier model (§11.1).
A missed nontrivial frequency admits a uniform hyperplane law. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem shadow_character_values (h₂ : ∀ x : G, x+x=0) (s : AddChar G ℂ)
    (x : G) : s x = 1 ∨ s x = -1 := by
  have hs : s x * s x = 1 := by rw [← s.map_add_eq_mul, h₂, s.map_zero_eq_one]
  have hf : (s x - 1) * (s x + 1) = 0 := by
    calc
      _ = s x * s x - 1 := by ring
      _ = 0 := by rw [hs, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

theorem shadow_nontrivial_sign_sum_zero (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (hs : s ≠ 1) : (∑ x, sign s x) = 0 := by
  classical
  have he : ∃ a, s a ≠ 1 := by
    by_contra! h
    apply hs
    ext a
    simp [h a]
  obtain ⟨a, ha⟩ := he
  have ha' : sign s a = -1 := by
    rcases shadow_character_values h₂ s a with h | h
    · exact (ha h).elim
    · simp [sign, h]
  have ht := Equiv.sum_comp (translateEquiv a) (sign s)
  change (∑ x, sign s (a+x)) = ∑ x, sign s x at ht
  simp only [← sign_mul h₂, ha', neg_one_mul, Finset.sum_neg_distrib] at ht
  linarith only [ht]

theorem shadow_full_moments_uniform (h₂ : ∀ x : G, x+x=0) (p : G → ℝ)
    (h1 : ∑ x, p x = 1)
    (hvanish : ∀ s : AddChar G ℂ, s ≠ 1 → walshReal p s = 0) :
    ∀ a, p a = 1 / (Fintype.card G : ℝ) := by
  classical
  intro a
  let δ : G → ℝ := fun x => if x = a then 1 else 0
  have hw (s : AddChar G ℂ) : walshReal δ s = sign s a := by
    unfold walshReal δ
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  have hv : (∑ s, walshReal δ s * walshReal p s) = 1 := by
    rw [Finset.sum_eq_single (1 : AddChar G ℂ)]
    · rw [hw, walsh_at_trivial p 1 (fun x => by simp [sign]), h1]
      simp [sign]
    · intro s _ hs
      simp only [hvanish s hs, mul_zero]
    · simp
  have hp : (∑ x, δ x * p x) = p a := by
    unfold δ
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [walsh_pairing h₂, hp] at hv
  apply (eq_div_iff (by positivity : (Fintype.card G : ℝ) ≠ 0)).mpr
  linarith only [hv]

theorem shadow_uniform_entropy (p : G → ℝ)
    (hp : ∀ x, p x = 1 / (Fintype.card G : ℝ)) (h1 : ∑ x, p x = 1) :
    entropy p = Real.log (Fintype.card G : ℝ) := by
  classical
  let M : ℝ := Fintype.card G
  have hm : 0 < M := by dsimp [M]; positivity
  have he (x : G) : Real.negMulLog (p x) = p x * Real.log M := by
    unfold Real.negMulLog
    have hx : p x = 1 / M := hp x
    rw [hx, Real.log_div (by norm_num) hm.ne', Real.log_one, zero_sub]
    ring
  unfold entropy
  simp_rw [he]
  rw [← Finset.sum_mul, h1, one_mul]

noncomputable def shadowHyperplaneLaw (s : AddChar G ℂ) (x : G) : ℝ :=
  (1 + sign s x) / (Fintype.card G : ℝ)

theorem shadow_hyperplane_law (h₂ : ∀ x : G, x+x=0)
    (s : AddChar G ℂ) (hs : s ≠ 1) :
    (∀ x, 0 ≤ shadowHyperplaneLaw s x) ∧
      (∑ x, shadowHyperplaneLaw s x) = 1 ∧
      (∀ t : AddChar G ℂ, t ≠ 1 → t ≠ s → walshReal (shadowHyperplaneLaw s) t = 0) ∧
      entropy (shadowHyperplaneLaw s) = Real.log (Fintype.card G : ℝ) - Real.log 2 := by
  classical
  let M : ℝ := Fintype.card G
  have hm : 0 < M := by dsimp [M]; positivity
  let q := shadowHyperplaneLaw s
  have ha (x : G) : q x = 0 ∨ q x = 2/M := by
    rcases shadow_character_values h₂ s x with hx | hx
    · right
      unfold q shadowHyperplaneLaw sign M
      rw [hx]
      norm_num
    · left
      simp [q, shadowHyperplaneLaw, sign, hx]
  have hn (x : G) : 0 ≤ q x := by
    rcases ha x with h | h
    · simp [h]
    · rw [h]
      positivity
  have ht : ∑ x, q x = 1 := by
    change (∑ x, (1+sign s x)/M) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, shadow_nontrivial_sign_sum_zero h₂ s hs]
    simp [M, hm.ne', show (Fintype.card G : ℝ) ≠ 0 from hm.ne']
  have hw (t : AddChar G ℂ) (ht1 : t ≠ 1) (hts : t ≠ s) : walshReal q t = 0 := by
    unfold walshReal
    calc
      _ = ∑ x, (sign t x + sign (s*t) x) / M := by
        apply Finset.sum_congr rfl
        intro x _
        change ((1 + sign s x)/M) * sign t x = _
        rw [binary_character_sign_product h₂]
        ring
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib,
          shadow_nontrivial_sign_sum_zero h₂ t ht1,
          shadow_nontrivial_sign_sum_zero h₂ (s*t)
            (binary_character_product_ne_one h₂ s t (Ne.symm hts))]
        simp
  refine ⟨hn, ht, hw, ?_⟩
  have he (x : G) : Real.negMulLog (q x) = q x * (Real.log M - Real.log 2) := by
    rcases ha x with h | h
    · simp [h]
    · unfold Real.negMulLog
      rw [h, Real.log_div (by norm_num) hm.ne']
      ring
  change entropy q = Real.log M - Real.log 2
  unfold entropy
  simp_rw [he]
  rw [← Finset.sum_mul, ht, one_mul]

/-- Saturation is equivalent to testing every nontrivial character.
This is the hidden-law part of §11.1, independent of orbit enumeration. -/
theorem shadow_saturation_iff_full_test (h₂ : ∀ x : G, x+x=0)
    (B : Finset (AddChar G ℂ)) (hB : (1 : AddChar G ℂ) ∈ B) :
    (∀ p : G → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
       (∀ s ∈ B, s ≠ 1 → walshReal p s = 0) → entropy p = Real.log (Fintype.card G : ℝ)) ↔
      B = Finset.univ := by
  classical
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro s
    by_contra hs
    have hs1 : s ≠ 1 := by
      rintro rfl
      exact hs hB
    obtain ⟨hp, ht, hw, he⟩ := shadow_hyperplane_law h₂ s hs1
    have he' := h _ hp ht (fun t htB ht1 => hw t ht1 (fun htEq => hs (htEq ▸ htB)))
    rw [he] at he'
    have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
    linarith only [he', hlog]
  · rintro rfl p _ h1 hw
    exact shadow_uniform_entropy p
      (shadow_full_moments_uniform h₂ p h1 (fun s hs => hw s (mem_univ s) hs)) h1

end Nightfall.GEv6
