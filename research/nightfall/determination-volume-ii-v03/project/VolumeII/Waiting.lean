import VolumeII.Execution
namespace VolumeII.Network
open Plant Cuts Finset
abbrev Gaps := List (ℕ × (J → Bool))

def phases (t : T) : Gaps → Schedule
  | [] => []
  | (n,e)::g => (t+n,e) :: phases (t+n) g

def slow (t : T) : Schedule → Gaps
  | [] => []
  | (r,e)::u => (wait t r,e) :: slow r u

def recordEq (z w : State) (tailTime : ℕ) : Gaps → Prop
  | [] => Quiet z w tailTime
  | (n,e)::g => Quiet z w n ∧ recordEq (call e (advance z n)) (call e (advance w n)) tailTime g

theorem realizes (t : T) (u : Schedule) : phases t (slow t u) = u := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨r,e⟩ := a
    rw [slow,phases,alignment,ih]

theorem actual (t : T) (u : Schedule) (z w : State) :
    recordEq z w 78 (slow t u) ↔ Trial t z w u := by
  induction u generalizing t z w with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨r,e⟩ := a
    rw [slow,recordEq,Trial,ih]

theorem dominate (t : T) (g : Gaps) (tailTime : ℕ) (z w : State)
    (h : Trial t z w (phases t g)) : recordEq z w tailTime g := by
  induction g generalizing t z w with
  | nil =>
    have b := ((trajectory ..).mp h).1
    exact fun k _ => (base_advance b k).1
  | cons a g ih =>
    obtain ⟨n,e⟩ := a
    obtain ⟨b,r⟩ := (trajectory ..).mp h
    rw [recordEq]
    refine ⟨fun k _ => (base_advance b k).1,ih (t+n) _ _ ?_⟩
    rw [trajectory,branch_step (base_advance b n)]
    intro x m j hit
    exact (pullback b n t _ _).mpr (r x m j hit)

def CanRecover (u : Schedule) := ∃ g : Gaps, ∃ d : ℕ, phases 0 g = u ∧
  ∀ z w, recordEq z w d g → z = w

theorem wait_optimal (u : Schedule) : CanRecover u ↔ separates u := by
  constructor
  · rintro ⟨g,d,rfl,h⟩ z w p
    exact h z w (dominate 0 g d z w p)
  · intro h
    exact ⟨slow 0 u,78,realizes _ _,fun z w r => h z w ((actual ..).mp r)⟩

def profile (u : Schedule) : Profile :=
  fun j => univ.filter (fun r => ∃ p ∈ u, p.1 = r ∧ p.2 j = true)

theorem trajectory_code (u : Schedule) (t : T) (z w : State) :
    code t (profile u) z = code t (profile u) w ↔ Trial t z w u := by
  rw [trajectory]
  constructor
  · intro e
    obtain ⟨c,h⟩ := Prod.ext_iff.mp e
    obtain ⟨s,q⟩ := Prod.ext_iff.mp h
    refine ⟨⟨c,s⟩,?_⟩
    intro p m j a
    exact congrFun (congrArg Subtype.val (congrFun q j))
      ⟨p.1,mem_filter.mpr ⟨mem_univ _,p,m,rfl,a⟩⟩
  · rintro ⟨⟨hc,hs⟩,hr⟩
    refine Prod.ext hc (Prod.ext hs (funext fun j => Subtype.ext (funext ?_)))
    rintro ⟨r,a⟩
    obtain ⟨p,m,rfl,h⟩ := (mem_filter.mp a).2
    exact hr p m j h

theorem phase_price (u : Schedule) (n : ℕ) :
    (∃ enc : State → (Fin n → T), ∀ z w, enc z = enc w → Trial 0 z w u) ↔
    79 + (∑ j, min 2 (profile u j).card) ≤ n := by
  have count : Fintype.card (Fin n → T) = 3^n := by simp [T,ZMod.card]
  constructor
  · rintro ⟨enc,h⟩
    have l := minimum_symbols enc _ (onto 0 (profile u))
      (fun z w e => (trajectory_code u 0 z w).mpr (h _ _ e))
    rw [memory_count,count] at l
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp l
  · intro hn
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Mem 0 (profile u)) ≤ Fintype.card (Fin n → T) by
        rw [memory_count,count]; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr hn)
    exact ⟨f ∘ code 0 (profile u),fun z w e => (trajectory_code u 0 z w).mp (f.injective e)⟩

theorem motion_with_free_waits (z : ℕ) (hz : z ≤ 5) :
    IsLeast {n | ∃ w : Cuts.Plan, w.length = n ∧
      ∀ h, allowed z w h → CanRecover (execute h)} (price z) := by
  simp_rw [wait_optimal]
  exact end_to_end_motion z hz
end VolumeII.Network
