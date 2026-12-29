import VolumeII.Memory
namespace VolumeII.Plant
/-! A schedule lists requested phases and effective hit sets in order.
Quiet n compares the initial center and the next n readings.
Trial executes a rotation plus alignment before a call, and a last rotation.
The proof uses no replacement or restart between calls. -/
abbrev Schedule := List (T × (J → Bool))

def advance (z : State) : ℕ → State
  | 0 => z
  | n+1 => advance (tick z) n

def Quiet (z w : State) (n : ℕ) := ∀ k ≤ n, (advance z k).c = (advance w k).c
def EqualBase (z w : State) := z.c = w.c ∧ z.s = w.s

theorem base_tick {z w : State} (h : EqualBase z w) : EqualBase (tick z) (tick w) :=
  ⟨by simp [tick,h.1,h.2],by simp [tick,h.2]⟩

theorem base_advance {z w : State} (h : EqualBase z w) (n : ℕ) :
    EqualBase (advance z n) (advance w n) := by
  induction n generalizing z w with
  | zero => exact h
  | succ n ih => exact ih (base_tick h)

theorem one_visit {z w : State} (i : ℕ) (h : Quiet z w (i+1)) : z.s i = w.s i := by
  induction i generalizing z w with
  | zero =>
    have a : z.c = w.c := h 0 (by decide)
    have b : z.c + z.s 0 = w.c + w.s 0 := h 1 (by decide)
    rw [a] at b
    simpa using add_left_cancel b
  | succ i ih =>
    have e : Quiet (tick z) (tick w) (i+1) := fun k h' => h (k+1) (by omega)
    simpa [tick] using ih e

theorem rotation (z w : State) {n : ℕ} (hn : 78 ≤ n) :
    Quiet z w n ↔ EqualBase z w := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),funext fun j => ?_⟩
    have a := ZMod.val_lt j
    simpa using (one_visit (z:=z) (w:=w) j.val (fun k l => h k (by omega)))
  · exact fun h k _ => (base_advance h k).1

theorem pullback {z w : State} (h : EqualBase z w) (n : ℕ) (t r : T) (j : J) :
    row (t+n) r (advance z n) j = row (t+n) r (advance w n) j ↔
      row t r z j = row t r w j := by
  induction n generalizing z w t with
  | zero => simp [advance]
  | succ n ih =>
    rw [show t+((n+1 : ℕ) : T) = (t+1)+n by push_cast; ring,advance,advance,
      ih (base_tick h),moving_row,moving_row,h.1,add_left_inj]

def wait (t r : T) : ℕ := 78 + (r-t).val
theorem alignment (t r : T) : t + (wait t r : T) = r := by
  simp [wait,show (78 : T) = 0 by decide]
theorem duration (t r : T) : 78 ≤ wait t r ∧ wait t r ≤ 80 := by
  have := ZMod.val_lt (r-t)
  unfold wait
  omega

def time (t : T) : Schedule → ℕ
  | [] => 78
  | (r,_) :: rest => wait t r + time r rest

theorem passive_budget (t : T) (w : Schedule) : time t w ≤ 78 + 80*w.length := by
  induction w generalizing t with
  | nil => simp [time]
  | cons a w ih =>
    obtain ⟨r,e⟩ := a
    rw [time,List.length_cons]
    have := (duration t r).2
    have := ih r
    omega

def Trial (t : T) (z w : State) : Schedule → Prop
  | [] => Quiet z w 78
  | (r,e) :: rest =>
    Quiet z w (wait t r) ∧ Trial r (call e (advance z (wait t r)))
      (call e (advance w (wait t r))) rest

def Reads (t : T) (z w : State) (u : Schedule) :=
  ∀ a ∈ u, ∀ j, a.2 j = true → row t a.1 z j = row t a.1 w j

theorem transport {z w : State} {e : J → Bool} (h : ∀ j, e j = true → z.x j = w.x j)
    (t r : T) (j : J) :
    row t r (call e z) j = row t r (call e w) j ↔ row t r z j = row t r w j := by
  cases a : e j with
  | false => simp [row,call,a]
  | true => simp [row,call,a,h j a]

theorem branch_step {z w : State} (h : EqualBase z w) (r : T) (e : J → Bool)
    (u : Schedule) :
    (EqualBase (call e z) (call e w) ∧ Reads r (call e z) (call e w) u) ↔
      Reads r z w ((r,e)::u) := by
  constructor
  · rintro ⟨b,c⟩ a m j hit
    have eq (k) (hk : e k = true) : z.x k = w.x k := by
      simpa [call,hk,h.2] using congrFun b.2 k
    rcases List.mem_cons.mp m with rfl|mem
    · simpa [row] using eq j hit
    · exact (transport eq _ _ _).mp (c a mem j hit)
  · intro b
    have eq (j) (hj : e j = true) : z.x j = w.x j := by
      simpa [row] using b (r,e) (by simp) j hj
    refine ⟨⟨h.1,funext fun j => ?_⟩,?_⟩
    · cases a : e j with
      | false => simp [call,a,h.2]
      | true => simp [call,a,h.2,eq j a]
    · exact fun a m j hit => (transport eq _ _ _).mpr (b a (List.mem_cons_of_mem _ m) j hit)

theorem trajectory (u : Schedule) (t : T) (z w : State) :
    Trial t z w u ↔ EqualBase z w ∧ Reads t z w u := by
  induction u generalizing t z w with
  | nil => simp [Trial,rotation z w (le_refl 78),Reads]
  | cons a u ih =>
    obtain ⟨r,e⟩ := a
    rw [Trial,rotation z w (duration t r).1,ih]
    apply and_congr_right
    intro b
    rw [branch_step (base_advance b _)]
    have q (a : T) (j : J) := pullback b (wait t r) t a j
    simp only [alignment] at q
    unfold Reads
    simp only [q]

theorem phase_suffices (u : Schedule) (t : T) (z w : State) (h : Trial t z w u)
    (cover : ∀ j, ∃ a ∈ u, ∃ b ∈ u, a.2 j = true ∧ b.2 j = true ∧ a.1 ≠ b.1) :
    z = w := by
  obtain ⟨⟨hc,hs⟩,v⟩ := (trajectory ..).mp h
  have both (j : J) : z.x j = w.x j ∧ z.y j = w.y j := by
    obtain ⟨a,ma,b,mb,ha,hb,d⟩ := cover j
    exact two_rows (a:=a.1-t) (b:=b.1-t) (fun q => d (sub_left_inj.mp q))
      (v _ ma _ ha) (v _ mb _ hb)
  have hx : z.x = w.x := funext fun j => (both j).1
  have hy : z.y = w.y := funext fun j => (both j).2
  cases z; cases w
  simp_all
end VolumeII.Plant
