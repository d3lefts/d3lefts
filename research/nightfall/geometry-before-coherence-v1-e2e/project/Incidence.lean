import Marginals

namespace Nightfall.GeometryBeforeCoherence

-- Actual coefficient rows of the binary tensor evaluation code.
def row : (n : ℕ) → Site n → Word n
  | 0, _ => 1
  | n+1, (i,s) =>
    if i = 0 then (row n s,zero n)
    else if i = 1 then (zero n,row n s)
    else (row n s,row n s)

def dot : (n : ℕ) → Word n → Word n → ZMod 2
  | 0, a, b => a*b
  | n+1, (a,b), (c,d) => dot n a c+dot n b d

theorem dot_zero_right (n : ℕ) (a : Word n) : dot n a (zero n) = 0 := by
  induction n with
  | zero => simp [dot,zero]
  | succ n ih =>
    rcases a with ⟨a,b⟩
    change dot n a (zero n)+dot n b (zero n) = 0
    rw [ih a,ih b]
    simp

theorem eval_dot_row (n : ℕ) (w : Word n) (s : Site n) :
    eval n w s = dot n w (row n s) := by
  induction n with
  | zero => simp [eval,dot,row]
  | succ n ih =>
    rcases w with ⟨a,b⟩
    rcases s with ⟨i,s⟩
    fin_cases i
    · change eval n a s = dot n a (row n s)+dot n b (zero n)
      rw [dot_zero_right,_root_.add_zero,ih a s]
    · change eval n b s = dot n a (zero n)+dot n b (row n s)
      rw [dot_zero_right,_root_.zero_add,ih b s]
    · change eval n (add n a b) s = dot n a (row n s)+dot n b (row n s)
      rw [eval_add,ih a s,ih b s]

theorem row_nonzero (n : ℕ) (s : Site n) : row n s ≠ zero n := by
  induction n with
  | zero => norm_num [row,zero]
  | succ n ih =>
    rcases s with ⟨i,s⟩
    fin_cases i <;> simp [row,zero,ih s]

theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro s t h; exact Subsingleton.elim s t
  | succ n ih =>
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    fin_cases i <;> fin_cases j <;>
      simp [row,zero,row_nonzero,ih.eq_iff] at h ⊢ <;> aesop

-- Three distinct sites form a coordinate line if the first coordinate
-- is constant and their suffixes form a line, or the first coordinates
-- are all distinct and the suffix is constant.
def coordinateLine : (n : ℕ) → Site n → Site n → Site n → Prop
  | 0, _, _, _ => False
  | n+1, (i,s), (j,t), (k,u) =>
    (i=j ∧ j=k ∧ coordinateLine n s t u) ∨
    (i≠j ∧ i≠k ∧ j≠k ∧ s=t ∧ t=u)

theorem row_sum_iff_line (n : ℕ) (s t u : Site n) :
    add n (row n s) (row n t) = row n u ↔ coordinateLine n s t u := by
  induction n with
  | zero => norm_num [add,row,coordinateLine] <;> decide
  | succ n ih =>
    rcases s with ⟨i,s⟩
    rcases t with ⟨j,t⟩
    rcases u with ⟨k,u⟩
    -- All 27 cases: two equal local factors and a different third are
    -- impossible by row_nonzero; three distinct local factors force
    -- identical suffixes by injectivity and binary add_eq_zero_iff.
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [row,add,coordinateLine,zero,add_zero,zero_add,
        add_eq_zero_iff,ih,row_nonzero,(row_injective n).eq_iff] <;> aesop

end Nightfall.GeometryBeforeCoherence
