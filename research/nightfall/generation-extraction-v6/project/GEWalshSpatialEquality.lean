import GEWalshCollision

/-! Spatial complementary slackness for the collision program. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem walsh_collision_spatial_slackness (h₂ : ∀ x : G, x+x=0)
    (F p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hF : ∀ x, 0 ≤ F x) (hF0 : 0 < F 0)
    (B : Finset (AddChar G ℂ)) (z : AddChar G ℂ) (hz : z ∈ B)
    (hztriv : ∀ x, sign z x = 1)
    (hvanish : ∀ s ∈ B, s ≠ z → walshReal p s = 0)
    (hcert : ∀ s, s ∉ B → walshReal F s ≤ 0)
    (heq : (∑ x, (p x)^2) =
      walshReal F z/((Fintype.card G : ℝ)*F 0)) :
    ∀ d, d ≠ 0 → F d * autoCorr p d = 0 := by
  classical
  have hqz : walshReal (autoCorr p) z = 1 := by
    rw [walsh_autocorr h₂,walsh_at_trivial p z hztriv,hp1,one_pow]
  have hqvanish (s : AddChar G ℂ) (hs : s ∈ B) (hne : s ≠ z) :
      walshReal (autoCorr p) s = 0 := by
    rw [walsh_autocorr h₂,hvanish s hs hne,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hq (s : AddChar G ℂ) : 0 ≤ walshReal (autoCorr p) s := by
    rw [walsh_autocorr h₂]
    exact sq_nonneg _
  have hu := collision_pairing_bound (walshReal F) (walshReal (autoCorr p))
    B z hz hqz hqvanish hcert hq
  rw [walsh_pairing h₂] at hu
  have hM : 0 < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hD : (Fintype.card G : ℝ) * F 0 ≠ 0 := mul_ne_zero hM.ne' hF0.ne'
  have he : (Fintype.card G : ℝ) * (F 0 * autoCorr p 0) = walshReal F z := by
    rw [autocorr_at_zero,heq,← mul_assoc,mul_div_cancel₀ _ hD]
  rw [← he] at hu
  have hupper : (∑ x, F x * autoCorr p x) ≤ F 0 * autoCorr p 0 := by
    by_contra! hh
    exact (not_lt_of_ge hu) (mul_lt_mul_of_pos_left hh hM)
  let f : G → ℝ := fun x => F x * autoCorr p x
  have hn (x : G) : 0 ≤ f x :=
    mul_nonneg (hF x) (autocorr_nonnegative p hp x)
  have hrest : (∑ x ∈ (univ : Finset G).erase 0, f x) ≤ 0 := by
    have hsplit := Finset.sum_erase_add (s := (univ : Finset G)) f (mem_univ (0 : G))
    change (∑ x : G, f x) ≤ f 0 at hupper
    linarith
  intro d hd
  have hle := Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset G).erase 0) => hn x)
    (Finset.mem_erase.mpr ⟨hd,mem_univ d⟩)
  exact le_antisymm (hle.trans hrest) (hn d)

theorem autocorr_positive_on_support_sum (h₂ : ∀ x : G, x+x=0)
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) {a b : G}
    (ha : 0 < p a) (hb : 0 < p b) :
    0 < autoCorr p (a+b) := by
  unfold autoCorr
  have h := Finset.single_le_sum
    (fun x (_ : x ∈ (univ : Finset G)) => mul_nonneg (hp x) (hp (x+(a+b))))
    (mem_univ a)
  rw [← add_assoc,h₂ a,zero_add] at h
  exact (mul_pos ha hb).trans_le h

end Nightfall.GEv6
