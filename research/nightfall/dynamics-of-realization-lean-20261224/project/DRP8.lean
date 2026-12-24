import DRS8

/-! # Theorem 5.2 and Sections 8.1, 8.2: proofs -/

namespace Nightfall.Realization

theorem proof_5_2 : claim_5_2 := by
  intro C J hJ
  have hd : ∀ c, J c c = 0 := fun c => by have := hJ c c; linarith
  constructor
  · intro F h0 hdiag hnet
    refine ⟨fun c d => F c d - posPart' J c d, fun c d => by ring, ?_, ?_, ?_⟩
    · intro c d
      by_cases h : c = d
      · rw [h]
      · have h1 := hnet c d h
        have h2 := hJ c d
        simp only [posPart']
        rcases max_cases (J c d) 0 with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rcases max_cases (J d c) 0 with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;> linarith
    · intro c d
      by_cases h : c = d
      · subst h; simp [posPart', hdiag, hd]
      · have h1 := hnet c d h
        have h2 := h0 c d
        have h3 := h0 d c
        simp only [posPart']
        rcases max_cases (J c d) 0 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rw [e1] <;> linarith
    · intro c; simp [posPart', hdiag, hd]
  · intro S hs h0 hdiag F
    have hprod : ∀ c d, F c d * F d c = S c d * (|J c d| + S c d) := by
      intro c d
      simp only [F, posPart']
      rw [hs d c, hJ d c]
      rcases le_total (J c d) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -J c d), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (by linarith : -J c d ≤ 0), abs_of_nonneg h]; ring
    have hiff : (∀ c d, c ≠ d → F c d * F d c = 0) ↔ ∀ c d, S c d = 0 := by
      constructor
      · intro H c d
        by_cases h : c = d
        · rw [h, hdiag]
        · have h1 := H c d h
          rw [hprod] at h1
          rcases mul_eq_zero.1 h1 with h2 | h2
          · exact h2
          · have := h0 c d; have := abs_nonneg (J c d); linarith
      · intro H c d _
        rw [hprod, H, zero_mul]
    refine ⟨fun c d => add_nonneg (le_max_right _ _) (h0 c d), fun c => ?_, fun c d => ?_, hiff,
      fun H c d => ?_⟩
    · simp [F, posPart', hdiag, hd]
    · simp only [F, posPart']
      rw [hs d c, hJ d c]
      rcases le_total (J c d) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -J c d)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith : -J c d ≤ 0)]; ring
    · have hS := hiff.1 H
      simp only [F, posPart', hS, add_zero]
      exact ⟨trivial, trivial, by rw [hJ d c]⟩

section
variable {C A B : Type} [Fintype C]

theorem agg_add (π : C → A) (M N : C → C → ℝ) (a b : A) :
    agg π (fun c d => M c d + N c d) a b = agg π M a b + agg π N a b := by
  classical
  simp only [agg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem agg_nonneg (π : C → A) {M : C → C → ℝ} (h : ∀ c d, 0 ≤ M c d) (a b : A) :
    0 ≤ agg π M a b :=
  Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => by split_ifs <;> simp [h]

theorem agg_swap (π : C → A) (M : C → C → ℝ) (a b : A) :
    agg π M b a = agg π (fun c d => M d c) a b := by
  classical
  simp only [agg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [and_comm]

theorem agg_comp [Fintype A] (π : C → A) (ρ : A → B) (M : C → C → ℝ) (x y : B) :
    agg (ρ ∘ π) M x y = agg ρ (agg π M) x y := by
  classical
  have h : ∀ a b, (if ρ a = x ∧ ρ b = y then agg π M a b else 0) =
      ∑ c, ∑ d, if π c = a then (if π d = b then (if ρ a = x ∧ ρ b = y then M c d else 0) else 0)
        else 0 := by
    intro a b
    split_ifs with h
    · simp only [agg]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : π c = a <;> by_cases h2 : π d = b <;> simp [h1, h2]
    · simp
  unfold agg at h ⊢
  simp only [h]
  symm
  calc ∑ a, ∑ b, ∑ c, ∑ d, (if π c = a then (if π d = b then
          (if ρ a = x ∧ ρ b = y then M c d else 0) else 0) else 0)
      = ∑ c, ∑ d, ∑ a, ∑ b, (if π c = a then (if π d = b then
          (if ρ a = x ∧ ρ b = y then M c d else 0) else 0) else 0) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single (π c)]
        · rw [Finset.sum_eq_single (π d)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp

theorem agg_pos (π : C → A) (J : C → C → ℝ) (a b : A) :
    agg π (posPart' J) a b = max (agg π J a b) 0 + Gam π J a b := by
  classical
  have h1 : agg π (posPart' J) a b = (agg π J a b + agg π (fun c d => |J c d|) a b) / 2 := by
    rw [← agg_add]
    simp only [agg, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · simp only [posPart']
      rcases le_total (J c d) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    · simp
  rw [h1, Gam]
  rcases le_total (agg π J a b) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

theorem agg_antisymm (π : C → A) {J : C → C → ℝ} (hJ : ∀ c d, J c d = -J d c) (a b : A) :
    agg π J a b = -agg π J b a := by
  classical
  rw [agg_swap π J a b]
  simp only [agg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · exact hJ c d
  · simp

theorem gam_symm (π : C → A) {J : C → C → ℝ} (hJ : ∀ c d, J c d = -J d c) (a b : A) :
    Gam π J a b = Gam π J b a := by
  simp only [Gam]
  rw [agg_antisymm π hJ a b, abs_neg, agg_swap π (fun c d => |J c d|) a b]
  have : (fun c d => |J d c|) = fun c d => |J c d| := by
    funext c d; rw [hJ d c, abs_neg]
  rw [this]

theorem gam_nonneg (π : C → A) (J : C → C → ℝ) (a b : A) : 0 ≤ Gam π J a b := by
  classical
  have : |agg π J a b| ≤ agg π (fun c d => |J c d|) a b := by
    simp only [agg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> simp
  simp only [Gam]; linarith

theorem gam_comp [Fintype A] (π : C → A) (ρ : A → B) (J : C → C → ℝ) (x y : B) :
    Gam (ρ ∘ π) J x y = agg ρ (Gam π J) x y + Gam ρ (agg π J) x y := by
  have h1 := agg_pos (ρ ∘ π) J x y
  rw [agg_comp, agg_comp] at h1
  have h2 : agg π (posPart' J) = fun a b => posPart' (agg π J) a b + Gam π J a b := by
    funext a b; exact agg_pos π J a b
  rw [h2, agg_add, agg_pos] at h1
  linarith

end

theorem proof_8_1 : claim_8_1 := by
  intro C A B _ _ π ρ J S hJ hS h0 _ F S'
  have hF : ∀ a b, agg π F a b = max (agg π J a b) 0 + agg π S a b + Gam π J a b := by
    intro a b
    show agg π (fun c d => posPart' J c d + S c d) a b = _
    rw [agg_add, agg_pos]; ring
  have hSs : ∀ a b, agg π S a b = agg π S b a := by
    intro a b
    rw [agg_swap π S a b]
    congr 1; funext c d; exact hS c d
  refine ⟨fun a b _ => hF a b, fun a b => ⟨gam_symm π hJ a b, gam_nonneg π J a b⟩,
    fun x y _ => gam_comp π ρ J x y, fun a b _ => ?_, fun a b => ⟨?_, ?_⟩, fun x y _ => ?_⟩
  · rw [hF]; simp only [S', posPart']; ring
  · simp only [S']; rw [hSs a b, gam_symm π hJ a b]
  · exact add_nonneg (agg_nonneg π h0 a b) (gam_nonneg π J a b)
  · show agg (ρ ∘ π) (fun c d => posPart' J c d + S c d) x y = _
    rw [agg_add, agg_pos, gam_comp, agg_comp, agg_comp]; ring

theorem proof_8_2 : claim_8_2 := by
  constructor
  · intro C A _ π J hJ a b _
    have h1 := agg_pos π J a b
    have h2 := agg_pos π J b a
    rw [agg_antisymm π hJ b a, gam_symm π hJ b a] at h2
    have hm : min (agg π (posPart' J) a b) (agg π (posPart' J) b a) = Gam π J a b := by
      rw [h1, h2]
      rcases le_total (agg π J a b) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -agg π J a b), min_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith : -agg π J a b ≤ 0),
          min_eq_right (by linarith)]
        ring
    refine ⟨hm, by rw [hm]; exact h1, ?_⟩
    rw [h1, h2]
    rcases le_total (agg π J a b) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -agg π J a b)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith : -agg π J a b ≤ 0)]; ring
  · refine ⟨!![0, -1, 1; 1, 0, -1; -1, 1, 0], ![0, 0, 1], ?_, ?_⟩
    · intro c d
      fin_cases c <;> fin_cases d <;> simp
    · simp [agg, posPart', Fin.sum_univ_three]

end Nightfall.Realization
