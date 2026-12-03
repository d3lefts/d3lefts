import GEShadow
import GEOneQueryFourier
import GEComponent

/-! Section 11.4–11.7: actual finite Walsh transform and autocorrelation.
This supplies the analytic part of the collision certificate, including
tight support at equality. The explicit order-four orbit table must still
be realized by its own exact checker. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

section Walsh
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def walshReal (p : G → ℝ) (s : AddChar G ℂ) : ℝ :=
  ∑ x, p x * sign s x

noncomputable def autoCorr (p : G → ℝ) (d : G) : ℝ :=
  ∑ x, p x * p (x+d)

theorem autocorr_nonnegative (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (d : G) :
    0 ≤ autoCorr p d :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hp (x+d))

theorem autocorr_at_zero (p : G → ℝ) :
    autoCorr p 0 = ∑ x, (p x)^2 := by
  simp [autoCorr,pow_two]

/-- Actual Walsh transform of an autocorrelation is the square of the
original transform, with no normalization hidden in the definition. -/
theorem walsh_autocorr (h₂ : ∀ x : G, x+x=0) (p : G → ℝ)
    (s : AddChar G ℂ) :
    walshReal (autoCorr p) s = (walshReal p s)^2 := by
  classical
  unfold walshReal autoCorr
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  have ht := Equiv.sum_comp (translateEquiv x)
    (fun y => (p x * sign s x)*(p y * sign s y))
  rw [← ht]
  apply Finset.sum_congr rfl
  intro d _
  have hsign : sign s x * sign s (x+d) = sign s d := by
    rw [Nightfall.StructuralInformation.T2UniformParseval.sign_mul h₂,
      ← add_assoc,h₂,zero_add]
  change (p x*p (x+d))*sign s d =
    (p x*sign s x)*(p (x+d)*sign s (x+d))
  calc
    _ = (p x*p (x+d))*(sign s x*sign s (x+d)) := by rw [hsign]
    _ = _ := by ring

theorem walsh_at_trivial (p : G → ℝ) (z : AddChar G ℂ)
    (hz : ∀ x, sign z x = 1) : walshReal p z = ∑ x, p x := by
  simp [walshReal,hz]

/-- The bilinear pairing follows directly from the certified finite
character orthogonality theorem, without an assumed Fourier table. -/
theorem walsh_pairing (h₂ : ∀ x : G, x+x=0) (F q : G → ℝ) :
    (∑ s : AddChar G ℂ, walshReal F s * walshReal q s) =
      (Fintype.card G : ℝ)*∑ x, F x*q x := by
  classical
  calc
    _ = ∑ s : AddChar G ℂ, ∑ x : G, ∑ y : G,
          (F x*q y)*(sign s x*sign s y) := by
      apply Finset.sum_congr rfl
      intro s _
      unfold walshReal
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : G, ∑ y : G, (F x*q y)*(∑ s : AddChar G ℂ, sign s x*sign s y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [sign_orthog h₂,mul_ite,mul_zero]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

theorem autocorr_pairing_lower (h₂ : ∀ x : G, x+x=0)
    (F p : G → ℝ) (hF : ∀ x, 0 ≤ F x) (hp : ∀ x, 0 ≤ p x) :
    (Fintype.card G : ℝ)*F 0*(∑ x, (p x)^2) ≤
      ∑ s : AddChar G ℂ, walshReal F s * walshReal (autoCorr p) s := by
  classical
  rw [walsh_pairing h₂, ← autocorr_at_zero]
  have h : F 0*autoCorr p 0 ≤ ∑ x, F x*autoCorr p x :=
    Finset.single_le_sum (fun x _ => mul_nonneg (hF x) (autocorr_nonnegative p hp x))
      (Finset.mem_univ 0)
  calc
    (Fintype.card G : ℝ)*F 0*autoCorr p 0 =
        (Fintype.card G : ℝ)*(F 0*autoCorr p 0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Proposition 11.4 with the actual probability law, actual
autocorrelation and actual Walsh transform, not symbolic pairing inputs. -/
theorem walsh_collision_certificate (h₂ : ∀ x : G, x+x=0)
    (F p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (B : Finset (AddChar G ℂ)) (z : AddChar G ℂ) (hz : z ∈ B)
    (hztriv : ∀ x, sign z x = 1)
    (hvanish : ∀ s ∈ B, s ≠ z → walshReal p s = 0)
    (hcert : ∀ s, s ∉ B → walshReal F s ≤ 0) :
    (∑ x, (p x)^2) ≤ walshReal F z/((Fintype.card G : ℝ)*F 0) := by
  have hqz : walshReal (autoCorr p) z = 1 := by
    rw [walsh_autocorr h₂,walsh_at_trivial p z hztriv,hp1,one_pow]
  have hqvanish (s : AddChar G ℂ) (hs : s ∈ B) (hne : s ≠ z) :
      walshReal (autoCorr p) s = 0 := by
    rw [walsh_autocorr h₂,hvanish s hs hne,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hq (s : AddChar G ℂ) : 0 ≤ walshReal (autoCorr p) s := by
    rw [walsh_autocorr h₂]
    exact sq_nonneg _
  exact collision_cap _ _ _ _ _ (by positivity) hF0
    (autocorr_pairing_lower h₂ F p hF hp)
    (collision_pairing_bound _ _ B z hz hqz hqvanish hcert hq)

/-- Equality forces every off-ball frequency with strictly negative
certificate transform to vanish. This is the complementary-slackness
step used to reduce the seven-dimensional exclusion to the tight set. -/
theorem walsh_collision_tight_support (h₂ : ∀ x : G, x+x=0)
    (F p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (B : Finset (AddChar G ℂ)) (z : AddChar G ℂ) (hz : z ∈ B)
    (hztriv : ∀ x, sign z x = 1)
    (hvanish : ∀ s ∈ B, s ≠ z → walshReal p s = 0)
    (hcert : ∀ s, s ∉ B → walshReal F s ≤ 0)
    (heq : (∑ x, (p x)^2) =
      walshReal F z/((Fintype.card G : ℝ)*F 0)) :
    ∀ s, s ∉ B → walshReal F s < 0 → walshReal p s = 0 := by
  classical
  let a : AddChar G ℂ → ℝ := fun s => walshReal F s * (walshReal p s)^2
  let b : AddChar G ℂ → ℝ := fun s => if s = z then walshReal F z else 0
  have hab (s : AddChar G ℂ) : a s ≤ b s := by
    unfold a b
    by_cases h : s=z
    · subst s; rw [if_pos rfl,walsh_at_trivial p z hztriv,hp1,one_pow,mul_one]
    · rw [if_neg h]
      by_cases hB : s ∈ B
      · simp [hvanish s hB h]
      · exact mul_nonpos_of_nonpos_of_nonneg (hcert s hB) (sq_nonneg _)
  have hb : (∑ s, b s) = walshReal F z := by simp [b]
  have hlo : walshReal F z ≤ ∑ s, a s := by
    have h := autocorr_pairing_lower h₂ F p hF hp
    rw [heq] at h
    have hn : (Fintype.card G : ℝ)*F 0 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hn] at h
    simpa only [walsh_autocorr h₂,a] using h
  have hsum : (∑ s : AddChar G ℂ, (b s - a s)) = 0 := by
    rw [Finset.sum_sub_distrib,hb]
    have hup := Finset.sum_le_sum (fun s (_ : s ∈ (univ : Finset (AddChar G ℂ))) => hab s)
    rw [hb] at hup
    linarith
  intro s hs hn
  have hterm : b s-a s ≤ 0 := by
    have h := Finset.single_le_sum (fun i _ => sub_nonneg.mpr (hab i)) (mem_univ s)
    rwa [hsum] at h
  have hzero : b s-a s = 0 := le_antisymm hterm (sub_nonneg.mpr (hab s))
  have hne : s ≠ z := fun h => hs (h ▸ hz)
  change (if s=z then walshReal F z else 0)-walshReal F s*(walshReal p s)^2 = 0 at hzero
  rw [if_neg hne,zero_sub,neg_eq_zero] at hzero
  have hpz := (mul_eq_zero.mp hzero).resolve_left hn.ne
  rw [pow_two] at hpz
  rcases mul_eq_zero.mp hpz with h | h <;> exact h
end Walsh

section Entropy
variable {X : Type*} [Fintype X]

/-- Shannon entropy dominates the collision entropy on every finite
probability law, including zero atoms. Proof uses log t ≤ t-1. -/
theorem entropy_ge_collision (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    -Real.log (∑ x, (p x)^2) ≤ entropy p := by
  classical
  let c : ℝ := ∑ x, (p x)^2
  have hc : 0 < c := by
    have hn : ∃ x, 0 < p x := by
      by_contra! h
      have hs := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset X)) => h x)
      rw [hp1] at hs
      norm_num at hs
    obtain ⟨x,hx⟩ := hn
    exact (sq_pos_of_pos hx).trans_le
      (Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset X)) => sq_nonneg (p y)) (mem_univ x))
  have hpoint (x : X) :
      p x*Real.log (p x) ≤ p x*Real.log c + (p x)^2/c-p x := by
    by_cases h : p x = 0
    · simp [h]
    · have hx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h)
      have hl := Real.log_le_sub_one_of_pos (div_pos hx hc)
      rw [Real.log_div h hc.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl (hp x)
      have he : p x*(p x/c-1) = (p x)^2/c-p x := by ring
      rw [he] at hm
      linarith
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset X)) => hpoint x)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.sum_div,hp1,one_mul] at hs
  change (∑ x, p x*Real.log (p x)) ≤ Real.log c+c/c-1 at hs
  rw [div_self hc.ne'] at hs
  unfold entropy Real.negMulLog
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]
  change -Real.log c ≤ _
  linarith

end Entropy
end Nightfall.GEv6
