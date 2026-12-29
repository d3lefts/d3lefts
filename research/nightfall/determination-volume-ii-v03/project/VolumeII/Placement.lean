import VolumeII.Base
/-! Chapters 7–8. Domains are indexed by 0,...,t+g-1.
There are t surviving domains, g lost domains, f further path losses.
The ceiling of (f+1)/t equals f/t+1 for positive t. -/
namespace VolumeII.Placement
open Finset

def required (t g f : ℕ) := f+1 + g*(f/t+1)
def Holds (t g f : ℕ) (a : ℕ → ℕ) :=
  ∀ s ⊆ range (t+g), s.card = t → f+1 ≤ ∑ j ∈ s, a j

theorem minimum (t g f : ℕ) (a : ℕ → ℕ) (h : Holds t g f a) :
    required t g f ≤ ∑ j ∈ range (t+g), a j := by
  let small := (range (t+g)).filter fun i => a i ≤ f/t
  have sub : small ⊆ range (t+g) := filter_subset .. 
  have b : small.card < t := by
    by_contra! z
    obtain ⟨s,d,e⟩ := exists_subset_card_eq z
    have l := h s (d.trans sub) e
    have u := sum_le_card_nsmul s a (f/t) (fun i m => (mem_filter.mp (d m)).2)
    rw [e,smul_eq_mul] at u
    have := Nat.mul_div_le f t
    exact (Nat.not_succ_le_self f) (l.trans (u.trans (Nat.mul_div_le f t)))
  obtain ⟨s,p,r,e⟩ := exists_subsuperset_card_eq sub b.le (by simp)
  have z := h s r e
  have u : g*(f/t+1) ≤ ∑ j ∈ range (t+g) \ s, a j := by
    have a' (i) (hi : i ∈ range (t+g) \ s) : f/t+1 ≤ a i := by
      obtain ⟨m,n⟩ := mem_sdiff.mp hi
      exact Nat.lt_of_not_ge (fun l => n (p (mem_filter.mpr ⟨m,l⟩)))
    simpa [card_sdiff_of_subset r,e] using sum_le_sum a'
  rw [←sum_sdiff r]
  unfold required
  omega

theorem floors (b x : ℕ) (h : 0 < b) : ∑ j ∈ range b, (x+j)/b = x := by
  induction x with
  | zero =>
    exact sum_eq_zero fun j m => by simp [Nat.div_eq_of_lt (mem_range.mp m)]
  | succ x ih =>
    have h1 := sum_range_succ (fun j => (x+j)/b) b
    rw [sum_range_succ',ih,Nat.add_div_right x h] at h1
    simp only [Nat.add_zero] at h1
    simp_rw [show ∀ j, x.succ+j=x+(j+1) by intro;omega]
    omega

def spread (b n i j : ℕ) := ((i+1)*n+j)/b - (i*n+j)/b

theorem step (b n i j : ℕ) :
    spread b n i j + (i*n+j)/b = ((i+1)*n+j)/b :=
  Nat.sub_add_cancel (Nat.div_le_div_right (by rw [Nat.succ_mul];omega))

theorem row_sum (b n i : ℕ) (h : 0 < b) :
    ∑ j ∈ range b, spread b n i j = n := by
  have e := sum_congr (refl (range b)) (fun j _ => step b n i j)
  rw [sum_add_distrib,floors _ _ h,floors _ _ h,Nat.succ_mul] at e
  omega

theorem col_sum (b n j m : ℕ) (hj : j < b) :
    ∑ i ∈ range m, spread b n i j = (m*n+j)/b := by
  induction m with
  | zero => simp [Nat.div_eq_of_lt hj]
  | succ m ih =>
    rw [sum_range_succ,ih,add_comm]
    exact step b n m j

theorem robust_spread {t : ℕ} (pos : 0 < t) (g f i : ℕ) :
    Holds t g f (spread (t+g) (required t g f) i) := by
  intro s sub size
  let n := required t g f
  let k := f/t+1
  have bpos : 0 < t+g := by omega
  have ub : n ≤ (t+g)*k := by
    have z := (Nat.div_lt_iff_lt_mul pos).mp (show f/t < k from Nat.lt_succ_self _)
    unfold n required k
    rw [add_mul,mul_comm t]
    exact Nat.add_le_add_right z _
  have each (j : ℕ) (_ : j ∈ range (t+g) \ s) : spread (t+g) n i j ≤ k := by
    have a : (i+1)*n+j ≤ (i*n+j)+(t+g)*k := by rw [Nat.succ_mul];omega
    have d := Nat.div_le_div_right (c:=t+g) a
    rw [Nat.add_mul_div_left _ _ bpos] at d
    exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm k];exact d)
  have d := sum_le_card_nsmul _ _ _ each
  rw [card_sdiff_of_subset sub,card_range,size,Nat.add_sub_cancel_left,smul_eq_mul] at d
  have total := sum_sdiff (f := spread (t+g) n i) sub
  rw [row_sum _ _ _ bpos] at total
  change f+1 ≤ ∑ j ∈ s, spread (t+g) n i j
  have nn : n = f+1 + g*k := rfl
  change (∑ j ∈ range (t+g) \ s, spread (t+g) n i j) ≤ g*k at d
  omega

theorem capacity_iff (m t g f slots : ℕ) (pos : 0 < t) :
    (∃ a : ℕ → ℕ → ℕ, (∀ i ∈ range m, Holds t g f (a i)) ∧
       ∀ j ∈ range (t+g), ∑ i ∈ range m, a i j ≤ slots) ↔
       m * required t g f ≤ (t+g)*slots := by
  constructor
  · rintro ⟨a,h,c⟩
    have d := sum_le_sum (fun i hi => minimum _ _ _ _ (h i hi))
    have u := sum_le_sum c
    rw [sum_comm] at u
    simpa using d.trans u
  · intro cap
    refine ⟨spread (t+g) (required t g f),fun i _ => robust_spread pos g f i,?_⟩
    intro j hj
    have a := mem_range.mp hj
    rw [col_sum _ _ _ _ a]
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < t+g)).mpr
    rw [Nat.succ_mul,mul_comm slots]
    omega

theorem bank_slots (b m k L : ℕ) (hm : 0 < m) :
    (∃ a : ℕ → ℕ, (∀ j ∈ range b, m*a j ≤ L) ∧ k ≤ ∑ j ∈ range b, a j) ↔
      k ≤ b*(L/m) := by
  constructor
  · rintro ⟨a,h,g⟩
    have le := sum_le_card_nsmul (range b) a (L/m) (fun j hj =>
      (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm];exact h j hj))
    simpa using g.trans le
  · intro h
    exact ⟨fun _ => L/m,fun _ _ => Nat.mul_div_le _ _,by simpa⟩

theorem purchase (c d : ℝ) :
    12*c+3*d ≤ 16*c+2*d ↔ d ≤ 4*c := by constructor <;> intro h <;> linarith

theorem two_three :
    4*required 1 1 1 = 16 ∧ 4*required 2 1 1 = 12 ∧ 4*(3/4) < required 3 1 1 := by decide
end VolumeII.Placement
