import VolumeII.Dual
import VolumeII.Clock
/-! An index is stamped only if the corresponding certificate succeeds. -/
namespace VolumeII.Dual
open Packed Parity Commands Clock
open Cases (Row)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def stamps {α : Type} (check : ℕ → α → Bool) (l : List (ℕ × α)) :=
  l.foldr (fun p acc => if check p.1 p.2 then (1 <<< p.1) ||| acc else acc) 0

theorem stamped {α : Type} {check : ℕ → α → Bool} {l : List (ℕ × α)} {s : ℕ}
    (ok : (stamps check l).testBit s = true) : ∃ a, (s,a) ∈ l ∧ check s a = true := by
  induction l with
  | nil => simp [stamps] at ok
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    change (if check t a then (1 <<< t) ||| stamps check l else stamps check l).testBit s = true at ok
    have more (ok' : (stamps check l).testBit s = true) : ∃ b, (s,b) ∈ (t,a)::l ∧ check s b = true := by
      obtain ⟨b,hb,hc⟩ := ih ok'
      exact ⟨b,List.mem_cons_of_mem _ hb,hc⟩
    split at ok
    next h =>
      rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ok
      rcases ok with rfl|r
      · exact ⟨a,by simp,h⟩
      · exact more r
    next => exact more ok

def announcedOK (s : ℕ) (p : Script × Row) : Bool :=
  timed 234 0 p.1 && p.1.length == 8 && (p.1.all fun a => s.testBit a.2.val) &&
    audit 234 s p.1 p.2

def index (s : Mask) :=
  (if (0:Label) ∈ s then 1 else 0) ||| (if (1:Label) ∈ s then 2 else 0) |||
  (if (2:Label) ∈ s then 4 else 0) ||| (if (3:Label) ∈ s then 8 else 0) |||
  (if (4:Label) ∈ s then 16 else 0) ||| (if (5:Label) ∈ s then 32 else 0) |||
  (if (6:Label) ∈ s then 64 else 0) ||| (if (7:Label) ∈ s then 128 else 0)

theorem code (s : Mask) : survivors (index s) = s ∧ index s < 256 := by
  have bit' (p : Prop) [Decidable p] (a i : ℕ) :
      (if p then a else 0).testBit i = (decide p && a.testBit i) := by split <;> simp_all
  constructor
  · ext i
    simp only [survivors,index,Finset.mem_filter,Nat.testBit_or,bit']
    fin_cases i <;> simp [Nat.testBit]
  · have test : ∀ a b c d e f g h : Bool,
        ((if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) |||
        (if d then 8 else 0) ||| (if e then 16 else 0) ||| (if f then 32 else 0) |||
        (if g then 64 else 0) ||| (if h then 128 else 0) : ℕ) < 256 := by decide +kernel
    simpa [index] using test (decide ((0:Label) ∈ s)) (decide ((1:Label) ∈ s))
      (decide ((2:Label) ∈ s)) (decide ((3:Label) ∈ s)) (decide ((4:Label) ∈ s))
      (decide ((5:Label) ∈ s)) (decide ((6:Label) ∈ s)) (decide ((7:Label) ∈ s))

def four : Nat := 0x1011601161668011616681668688001161668166868801668688068808000
def many : Nat := 0xfffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000

theorem target : ∀ s : Fin 256, (four.testBit s.val = true ↔ (survivors s.val).card = 4) ∧
    (many.testBit s.val = true ↔ 4 ≤ (survivors s.val).card) := by decide +kernel

def labels (l : Script) : Cases.Word := l.map fun p => (p.1, p.2.val+1)
end VolumeII.Dual
