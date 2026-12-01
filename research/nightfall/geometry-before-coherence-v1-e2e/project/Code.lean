import Statements

namespace Nightfall.GeometryBeforeCoherence

theorem add_zero (n : ℕ) (a : Word n) : add n a (zero n) = a := by
  induction n with
  | zero => change a+0 = a; simp
  | succ n ih =>
    rcases a with ⟨a,b⟩
    change (add n a (zero n), add n b (zero n)) = (a,b)
    rw [ih a, ih b]

theorem zero_add (n : ℕ) (a : Word n) : add n (zero n) a = a := by
  induction n with
  | zero => change 0+a = a; simp
  | succ n ih =>
    rcases a with ⟨a,b⟩
    change (add n (zero n) a, add n (zero n) b) = (a,b)
    rw [ih a, ih b]

theorem add_eq_zero_iff (n : ℕ) (a b : Word n) : add n a b = zero n ↔ a = b := by
  induction n with
  | zero =>
    change a+b = (0 : ZMod 2) ↔ a = b
    fin_cases a <;> fin_cases b <;> decide
  | succ n ih =>
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    change (add n a b, add n c d) = (zero n,zero n) ↔ (a,c) = (b,d)
    simp only [Prod.mk.injEq, ih]

theorem weight_zero (n : ℕ) : weight n (zero n) = 0 := by
  induction n with
  | zero => simp [zero,weight]
  | succ n ih =>
    change weight n (zero n)+weight n (zero n)+weight n (add n (zero n) (zero n)) = 0
    rw [add_zero, ih]
    simp

theorem weight_physical (n : ℕ) (a : Word n) : physicalWeight n a = weight n a := by
  induction n with
  | zero => simp [physicalWeight,weight,eval,Site]
  | succ n ih =>
    rcases a with ⟨a,b⟩
    change (∑ s : Fin 3 × Site n, if eval (n+1) (a,b) s = 0 then 0 else 1) =
      weight n a+weight n b+weight n (add n a b)
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [eval]
    norm_num
    change physicalWeight n a+physicalWeight n b+physicalWeight n (add n a b) = _
    rw [ih a, ih b, ih (add n a b)]

theorem weight_lower (n : ℕ) (a : Word n) (ha : a ≠ zero n) :
    2^n ≤ weight n a := by
  induction n with
  | zero =>
    change 2^0 ≤ if a = (0 : ZMod 2) then 0 else 1
    have hn : a ≠ (0 : ZMod 2) := ha
    simp [hn]
  | succ n ih =>
    rcases a with ⟨a,b⟩
    change (a,b) ≠ (zero n,zero n) at ha
    change 2^(n+1) ≤ weight n a+weight n b+weight n (add n a b)
    by_cases h1 : a = zero n
    · have h2 : b ≠ zero n := by
        intro h2
        exact ha (by rw [h1,h2])
      rw [h1,zero_add,weight_zero,pow_succ]
      have hb := ih b h2
      omega
    · by_cases h2 : b = zero n
      · rw [h2,add_zero,weight_zero,pow_succ]
        have hb := ih a h1
        omega
      · have ha' := ih a h1
        have hb' := ih b h2
        rw [pow_succ]
        omega

theorem basis_weight (n : ℕ) : weight n (basisWord n) = 2^n := by
  induction n with
  | zero => norm_num [weight,basisWord]
  | succ n ih =>
    change weight n (basisWord n)+weight n (zero n)+
      weight n (add n (basisWord n) (zero n)) = 2^(n+1)
    rw [add_zero,weight_zero,ih,pow_succ]
    omega

theorem sharp_distance : SharpDistance := by
  constructor
  · intro n a ha
    rw [weight_physical]
    exact weight_lower n a ha
  · intro n
    rw [weight_physical]
    exact basis_weight n

-- Line parity on the leading physical coordinate, for every suffix site.
theorem eval_add (n : ℕ) (a b : Word n) (s : Site n) :
    eval n (add n a b) s = eval n a s+eval n b s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    rcases s with ⟨i,s⟩
    change (if i = 0 then eval n (add n a b) s else
      if i = 1 then eval n (add n c d) s else
        eval n (add n (add n a b) (add n c d)) s) =
      (if i = 0 then eval n a s else if i = 1 then eval n c s else eval n (add n a c) s)+
      (if i = 0 then eval n b s else if i = 1 then eval n d s else eval n (add n b d) s)
    split_ifs <;> simp only [ih] <;> ring

theorem leading_line_parity (n : ℕ) (a b : Word n) (s : Site n) :
    eval (n+1) (a,b) (0,s)+eval (n+1) (a,b) (1,s) =
      eval (n+1) (a,b) (2,s) := by
  norm_num [eval]
  exact (eval_add n a b s).symm

end Nightfall.GeometryBeforeCoherence
