import VolumeII.Calendar

/-! Page 91. Each of the 235 physical registers sends one label. Its width is
charged separately, even when a central decoder pools the resulting messages. -/
namespace VolumeII.Plant
open Finset

def Individual (R : Finset T) (c : ℕ) (b x y : J → ℕ) : Prop :=
  ∃ (C : T → Fin c → T) (B : ∀ j, T → Fin (b j) → T)
    (X : ∀ j, T → Fin (x j) → T) (Y : ∀ j, T → Fin (y j) → T),
  ∀ (a a' : T) (u u' v v' w w' : J → T),
    C a = C a' → (∀ j, B j (u j) = B j (u' j)) →
    (∀ j, X j (v j) = X j (v' j)) → (∀ j, Y j (w j) = Y j (w' j)) →
      Same (cabinet R) 0 (pack a u v w) (pack a' u' v' w')

def bump (j : J) : J → T := fun k => if k = j then 1 else 0

theorem silent_slot (n : J → ℕ) (E : ∀ j, T → Fin (n j) → T)
    (j : J) (h : n j < 1) (k : J) : E k (bump j k) = E k 0 := by
  by_cases eq : k = j
  · subst k
    funext i
    exfalso
    have a := i.isLt
    omega
  · simp [bump,eq]

def widthY (R : Finset T) (j : J) : ℕ :=
  if j = 1 then (if ∃ r ∈ R, r ≠ 0 then 1 else 0) else 1

theorem widthY_iff (R : Finset T) (j : J) (d : ℕ) :
    widthY R j ≤ d ↔ ∀ r ∈ repair 1 R j, r ≠ 0 → 1 ≤ d := by
  by_cases h : j = 1
  · subst j
    by_cases k : ∃ r ∈ R, r ≠ 0
    · obtain ⟨v,hv,nv⟩ := k
      rw [widthY,ite_eq_left rfl,ite_eq_left (show ∃ r ∈ R, r ≠ 0 from ⟨v,hv,nv⟩),repair,ite_eq_left rfl]
      exact ⟨fun a _ _ _ => a,fun p => p v hv nv⟩
    · rw [widthY,ite_eq_left rfl,ite_eq_right k,repair,ite_eq_left rfl]
      exact ⟨fun _ r a u => (k ⟨r,a,u⟩).elim,fun _ => Nat.zero_le _⟩
  · rw [widthY,ite_eq_right h,repair,ite_eq_right h]
    exact ⟨fun a _ _ _ => a,fun p => p 1 (mem_univ 1) one_ne_zero⟩

theorem individual_iff (R : Finset T) (c : ℕ) (b x y : J → ℕ) :
    Individual R c b x y ↔
      1 ≤ c ∧ (∀ j, 1 ≤ b j) ∧ (∀ j, 1 ≤ x j) ∧ (∀ j, widthY R j ≤ y j) := by
  constructor
  · rintro ⟨C,B,X,Y,p⟩
    refine ⟨?_,?_,?_,?_⟩
    · by_contra! h
      have he : C 1 = C 0 := funext fun i => by exfalso; have := i.isLt; omega
      have e := (p 1 0 0 0 0 0 0 0 he (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).center
      exact one_ne_zero (show (1 : T) = 0 from e)
    · intro j
      by_contra! h
      have s := (p 0 0 (bump j) 0 0 0 0 0 rfl (silent_slot b B j h)
        (fun _ => rfl) (fun _ => rfl)).sums
      have e := congrFun s j
      simp [pack,bump] at e
    · intro j
      by_contra! h
      have s := (p 0 0 0 0 (bump j) 0 0 0 rfl (fun _ => rfl)
        (silent_slot x X j h) (fun _ => rfl)).sums
      have e := congrFun s j
      simp [pack,bump] at e
    · intro j
      apply (widthY_iff R j (y j)).mpr
      intro r hr nz
      by_contra! h
      obtain ⟨i,m⟩ := (calendar R j r).mp hr
      have q := (p 0 0 0 0 0 0 (bump j) 0 rfl (fun _ => rfl)
        (fun _ => rfl) (silent_slot y Y j h)).visible.2.2 r i j m
      apply nz
      simpa [row,pack,bump] using q
  · rintro ⟨hc,hb,hx,hy⟩
    refine ⟨fun a _ => a,fun _ a _ => a,fun _ a _ => a,fun _ a _ => a,?_⟩
    intro a a' u u' v v' w w' e f g h
    have eu : u = u' := funext fun j => congrFun (f j) ⟨0,hb j⟩
    have ev : v = v' := funext fun j => congrFun (g j) ⟨0,hx j⟩
    subst u'
    subst v'
    apply continuation_iff.mpr
    refine ⟨congrFun e ⟨0,hc⟩,rfl,?_⟩
    intro r i j m
    by_cases z : r = 0
    · simp [row,pack,z]
    · have hh := (widthY_iff R j _).mp (hy j) r ((calendar R j r).mpr ⟨i,m⟩) z
      have ew : w j = w' j := congrFun (h j) ⟨0,hh⟩
      simp [row,pack,ew]

def totalWidth (c : ℕ) (b x y : J → ℕ) :=
  c + (∑ j, b j) + (∑ j, x j) + ∑ j, y j

set_option maxHeartbeats 3000000
theorem register_price (R : Finset T) :
    IsLeast {n | ∃ c b x y, Individual R c b x y ∧ n = totalWidth c b x y}
      (if ∃ r ∈ R, r ≠ 0 then 235 else 234) := by
  have ones : (∑ _ : J, (1 : ℕ)) = 78 := by simp [J,ZMod.card]
  have wy : (∑ j, widthY R j) = 77 + (if ∃ r ∈ R, r ≠ 0 then 1 else 0) := by
    rw [← sum_erase_add _ _ (mem_univ (1 : J))]
    have e : (∑ j ∈ univ.erase (1 : J), widthY R j) = 77 := by
      rw [sum_congr rfl (g := fun _ => 1) (fun j hj => ?_)]
      · simp [card_erase_of_mem,J,ZMod.card]
      · simp [widthY,(mem_erase.mp hj).1]
    rw [e]
    simp [widthY]
  have opt : totalWidth 1 (fun _ => 1) (fun _ => 1) (widthY R) =
      (if ∃ r ∈ R, r ≠ 0 then 235 else 234) := by
    rw [totalWidth,ones,wy]
    split <;> rfl
  rw [← opt]
  constructor
  · exact ⟨1,(fun _ => 1),(fun _ => 1),widthY R,(individual_iff ..).mpr
      ⟨le_rfl,fun _ => le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩,rfl⟩
  · intro n hn
    change ∃ c b x y, Individual R c b x y ∧ n = totalWidth c b x y at hn
    obtain ⟨c,b,x,y,h,hn⟩ := hn
    rw [hn]
    change totalWidth 1 (fun _ => 1) (fun _ => 1) (widthY R) ≤ totalWidth c b x y
    unfold totalWidth
    obtain ⟨a,d,e,f⟩ := (individual_iff ..).mp h
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a
      (sum_le_sum fun j _ => d j)) (sum_le_sum fun j _ => e j))
      (sum_le_sum fun j _ => f j)
end VolumeII.Plant
