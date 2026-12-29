import VolumeII.Memory
import VolumeII.Experiment
namespace VolumeII.Plant
open Finset
open Cases (circuit)
def old (i : Fin 4) (j : J) : Bool :=
  circuit[j.val]!.testBit (if i.val = 3 then 8 else 2+i.val)
def restored (j : J) : Bool := circuit[j.val]!.testBit 7
def cabinet (R : Finset T) : Menu (Option (Fin 4)) :=
  fun r i j => match i with
  | none => decide (r ∈ R) && restored j
  | some k => old k j

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
theorem wire_old : ∀ j : J, j ≠ 1 → ∃ i, old i j = true := by decide +kernel
theorem wire_hidden : ∀ i, old i 1 = false := by decide +kernel
theorem wire_new : restored 1 = true := by decide +kernel

theorem calendar (R : Finset T) : Realizes (cabinet R) (repair 1 R) := by
  intro j r
  by_cases a : j = 1
  · subst j
    simp only [repair,ite_true]
    constructor
    · exact fun m => ⟨none,by simp [cabinet,m,wire_new]⟩
    · rintro ⟨_|i,m⟩
      · simpa [cabinet,wire_new] using m
      · simp [cabinet,wire_hidden] at m
  · obtain ⟨i,h⟩ := wire_old j a
    exact ⟨fun _ => ⟨some i,h⟩,fun _ => by simp [repair,a]⟩

theorem installed_price (R : Finset T) (n : ℕ) :
    Fits (cabinet R) n ↔ 233 + min 2 R.card ≤ n :=
  theorem24_1 1 R (calendar R) n

def hidden (x y : T) : State := ⟨0,fun _ => 0,
  fun j => if j = 1 then x else 0,fun j => if j = 1 then y else 0⟩

theorem nine_preparations (x y a b : T) :
    Same (cabinet ∅) 0 (hidden x y) (hidden a b) := by
  rw [continuation_iff]
  refine ⟨rfl,rfl,?_⟩
  intro r i j h
  have m := (calendar ∅ j r).mpr ⟨i,h⟩
  have ne : j ≠ 1 := by intro e;simp [e,repair] at m
  simp [row,hidden,ne]

theorem distinct : Function.Injective (fun p : T × T => hidden p.1 p.2) := by
  intro p q e
  exact Prod.ext (by simpa [hidden] using congrArg (fun z => z.x 1) e)
    (by simpa [hidden] using congrArg (fun z => z.y 1) e)

theorem closing (R : Finset T) :
    Same (cabinet R) 0 (hidden 0 0) (hidden 0 1) ↔ ∀ r ∈ R, r = 0 := by
  rw [continuation_iff]
  constructor
  · intro h r hr
    obtain ⟨i,m⟩ := (calendar R 1 r).mp (by simp [repair,hr])
    simpa [row,hidden,eq_comm] using h.2.2 r i 1 m
  · intro h
    refine ⟨rfl,rfl,?_⟩
    intro r i j m
    by_cases e : j = 1
    · subst j
      have hr := (calendar R _ _).mpr ⟨i,m⟩
      simp [repair] at hr
      simp [row,h r hr,hidden]
    · simp [row,hidden,e]

/-- Independent sensors may pool their labels only after initialization. -/
def Separate (R : Finset T) (b x y : ℕ) :=
  ∃ (B : T → Fin b → T) (X : T → Fin x → T) (Y : T → Fin y → T),
   ∀ a p q a' p' q', B a = B a' → X p = X p' → Y q = Y q' →
     a+p = a'+p' ∧ ∀ r ∈ R, p+r*q = p'+r*q'

theorem separate_iff (R : Finset T) (b x y : ℕ) :
    Separate R b x y ↔ 1 ≤ b ∧ 1 ≤ x ∧ (∀ r ∈ R, r ≠ 0 → 1 ≤ y) := by
  constructor
  · rintro ⟨B,X,Y,h⟩
    refine ⟨?_,?_,?_⟩
    · by_contra! n
      have a := (h 0 0 0 1 0 0 (funext fun i => by exfalso; have := i.isLt;omega) rfl rfl).1
      simp at a
    · by_contra! n
      have a := (h 0 0 0 0 1 0 rfl (funext fun i => by exfalso; have := i.isLt;omega) rfl).1
      simp at a
    · intro r m ne
      by_contra! n
      have a := (h 0 0 0 0 0 1 rfl rfl (funext fun i => by exfalso; have := i.isLt;omega)).2 r m
      simp [eq_comm,ne] at a
  · rintro ⟨u,v,w⟩
    refine ⟨fun a _ => a,fun p _ => p,fun q _ => q,?_⟩
    intro a p q a' p' q' e f g
    have ha : a = a' := congrFun e ⟨0,u⟩
    have hp : p = p' := congrFun f ⟨0,v⟩
    refine ⟨by rw [ha,hp],?_⟩
    intro r m
    by_cases h : r = 0
    · simp [hp,h]
    · have hq : q = q' := congrFun g ⟨0,w r m h⟩
      rw [hp,hq]

theorem separate_price (R : Finset T) :
    IsLeast {n | ∃ b x y, Separate R b x y ∧ n = 232+b+x+y}
      (if ∃ r ∈ R, r ≠ 0 then 235 else 234) := by
  constructor
  · split
    · exact ⟨1,1,1,(separate_iff ..).mpr ⟨le_rfl,le_rfl,fun _ _ _ => le_rfl⟩,rfl⟩
    next h => exact ⟨1,1,0,(separate_iff ..).mpr ⟨le_rfl,le_rfl,
      fun r m ne => (h ⟨r,m,ne⟩).elim⟩,rfl⟩
  · rintro n ⟨b,x,y,h,rfl⟩
    obtain ⟨u,v,w⟩ := (separate_iff ..).mp h
    split
    next e => obtain ⟨r,m,ne⟩ := e;have := w r m ne;omega
    next => omega
end VolumeII.Plant
