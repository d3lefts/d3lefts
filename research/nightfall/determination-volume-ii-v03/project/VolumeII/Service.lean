import VolumeII.Base
/-! Chapters 1–6, 9. Exact losses and mission reweighting. -/
namespace VolumeII.Service
open Finset
variable {I X : Type} [Fintype I] [Fintype X]

omit [Fintype X] in
theorem calibration_collision {Y : Type} (o : X → Y) (valid : X → Prop)
    (a b : X) (_ha : valid a) (_hb : ¬valid b) (e : o a = o b) :
    ¬ ∃ f : Y → Prop, f (o a) ∧ ¬ f (o b) := by
  rintro ⟨f,h,n⟩
  exact n (e ▸ h)

theorem alarm_costs :
    (3/4 : ℚ)*(7/4) + 1/4 = 25/16 ∧
    (3/4 : ℚ)*(3/2) + 1/4 = 11/8 ∧
    (3 : ℚ) + 16*(25/16) = 6 + 16*(11/8) ∧
    (3 : ℚ) + 24*(25/16) = 81/2 ∧ (6 : ℚ) + 24*(11/8) = 39 ∧
    (1/2 : ℚ)*(3/4)*(1/20) = 3/160 ∧
    (3/2 : ℚ) + 1/2*(2/4+(2+1+1)/(4*20)) = 71/40 ∧
    (71/40 : ℚ) > 7/4 := by norm_num

theorem mixture (p : ℝ) :
    (p*(3/160) ≤ 1/100 ↔ p ≤ 8/15) ∧
    (p ≤ 8/15 → 24 * (3/4*p*(7/4-3/2)) < 3) ∧
    (30 : ℝ)*(3/4*(8/15)*(7/4-3/2)) = 3 := by
  constructor
  · constructor <;> intro h <;> linarith
  · constructor
    · intro h; linarith
    · norm_num

theorem orthogonal_gain [DecidableEq I] (p : X → ℝ) (φ : I → X → ℝ) (b : I → ℝ)
    (ortho : ∀ i j, ∑ x, p x * φ i x * φ j x = if i = j then 1 else 0) :
    ∑ x, p x * (∑ i, b i * φ i x)^2 = ∑ i, (b i)^2 := by
  calc
    _ = ∑ x, ∑ i, ∑ j, b i*b j*(p x*φ i x*φ j x) := by
      apply sum_congr rfl
      intro x _
      rw [sq,sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, b i*b j*(∑ x, p x*φ i x*φ j x) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by simp [ortho,sq]

theorem pair_coefficient (b r s : ℝ) : (b*r*s)^2 = b^2*r^2*s^2 := by ring

theorem conditional_variance (p d : I → ℝ) (m : ℝ)
    (mass : ∑ i, p i = 1) (mean : ∑ i, p i*d i = m) :
    ∑ i, p i * (d i)^2 / 2 = m^2/2 + ∑ i, p i * (d i - m)^2 / 2 := by
  have a : ∑ i, p i * (d i - m)^2 / 2 =
      (∑ i, p i*(d i)^2/2) - (∑ i, p i*d i)*m + (∑ i, p i)*(m^2/2) := by
    rw [sum_mul,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [a,mean,mass]; ring

theorem shared_pair (p d : I → ℝ) :
    (∑ i, ∑ j, p i*p j*(d i*d j)/2) = (∑ i, p i*d i)^2/2 := by
  rw [sq,sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem paired_stand (a b c q : ℝ) (ab : q ≤ a+b) (bc : q ≤ b+c) (ac : q ≤ a+c) :
    3*q/2 ≤ a+b+c ∧ q/2 + q/2 = q ∧ q/2 + q/2 + q/2 = 3*q/2 :=
  ⟨by linarith,by ring,by ring⟩

def loss (m b c y : ℝ) := c - 2*y*b + y^2*m

theorem bayes (m b c y : ℝ) (hm : 0 < m) :
    loss m b c y = c - b^2/m + m*(y-b/m)^2 ∧ c - b^2/m ≤ loss m b c y := by
  have h : loss m b c y = c - b^2/m + m*(y-b/m)^2 := by
    unfold loss; field_simp; ring
  exact ⟨h,by rw [h]; exact le_add_of_nonneg_right (by positivity)⟩

omit [Fintype I] in
theorem compression [DecidableEq I] (A B : Finset I) (h : A ⊆ B) (fee op : ℝ) (p : 0 ≤ fee) :
    fee * A.card + op ≤ fee * B.card + op := by
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card h) p) _

theorem bellman {A B : Type} (ok : A → B → Prop) (cost : A → B → ℝ)
    (tail best : B → ℝ) (lb : ∀ a b, ok a b → best b ≤ cost a b)
    (witness : ∀ b, ∃ a, ok a b ∧ best b = cost a b) (v : ℝ) :
    (∀ a b, ok a b → v ≤ cost a b + tail b) ↔ ∀ b, v ≤ best b + tail b := by
  constructor
  · intro h b
    obtain ⟨a,t,u⟩ := witness b
    rw [u]; exact h a b t
  · exact fun h a b t => le_trans (h b) (by linarith [lb a b t])

theorem robust_box (w : I → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ l : I → ℝ, (∀ i, 1-r ≤ l i ∧ l i ≤ 1+r) → ∑ i, l i * w i ≤ 0) ↔
      r * ∑ i, |w i| ≤ -(∑ i, w i) := by
  have eq : ∑ i, (w i+r*|w i|) = (∑ i, w i) + r*∑ i, |w i| := by rw [sum_add_distrib,mul_sum]
  constructor
  · intro h
    let f := fun i => if 0 ≤ w i then 1+r else 1-r
    have a := h f (fun i => by unfold f;split <;> constructor <;> linarith)
    have b : ∑ i, f i * w i = ∑ i, (w i+r*|w i|) := by
      apply sum_congr rfl
      intro i _
      unfold f; split
      · next e => rw [abs_of_nonneg e];ring
      · next e => rw [abs_of_neg (lt_of_not_ge e)];ring
    linarith
  · intro h l hl
    apply le_trans _ (show ∑ i, (w i+r*|w i|) ≤ 0 by linarith)
    apply sum_le_sum
    intro i _
    rcases le_total 0 (w i) with a|a
    · rw [abs_of_nonneg a]; nlinarith [(hl i).2]
    · rw [abs_of_nonpos a]; nlinarith [(hl i).1]

theorem degraded_channel {A : Type} (old new : A → ℝ) (k : A)
    (simulates : ∀ a, old a ≤ new a) (fixed : new k = old k)
    (won : ∀ a, old k ≤ old a) : ∀ a, new k ≤ new a :=
  fun a => fixed.le.trans ((won a).trans (simulates a))

theorem flip : (3/4 : ℚ) * (1-2*(1/6)) = 1/2 := by norm_num
end VolumeII.Service
