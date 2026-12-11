import ApplicationStatements

namespace BranchMagic

/-- Theorem 10.5(a): real-coordinate form of the exact nontrivial disk
feasibility criterion. A complex b_i has real part a_i and imaginary
part b_i; w=x+iy. A nonvertical line has equation b_i=t*a_i. -/
def indexTwoDisk : Prop :=
  ∀ (I : Type) (a b : I → ℝ),
    (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      x ^ 2 + y ^ 2 + 2 * x ≤ 0 ∧
      (∀ i, x * b i + y * a i = 0)) ↔
    ∃ t : ℝ, ∀ i, b i = t * a i

/-- The final algebraic step of Theorem 10.5(c): an aligned family whose
complex squares sum to zero must vanish. The two equations are the
real and half-imaginary parts of the complex-square sum. -/
def indexTwoMoment : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → ℝ) (t : ℝ),
    (∀ i, b i = t * a i) →
    (∑ i, ((a i)^2 - (b i)^2)) = 0 →
    (∑ i, a i * b i) = 0 →
    ∀ i, a i = 0 ∧ b i = 0

/-- Proposition 17.2, counting converse: each q-bit transcript admits
at most one correct reconstructed state. This also covers arbitrary
adaptive selection, since the entire deterministic transcript is a
function of the state. The source is uniform on X. -/
def binaryRecoveryBound : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (q : ℕ)
    (T : X → Fin q → Bool) (decode : (Fin q → Bool) → X),
    (Finset.univ.filter (fun x => decode (T x) = x)).card ≤
      min (2^q) (Fintype.card X)

/-- Exact Steane complement access; the encoded off-diagonal partial
trace on an unauthorized subset vanishes because no mask pair agrees
on its complement. This is a finite instance, not the general CSS theorem. -/
def steaneComplementAccess : Prop :=
  ∀ S : Fin 128,
    steaneAuthorized (Nat.xor S.val 127) = !steaneAuthorized S.val

def steaneOffDiagonal : Prop :=
  ∀ S : Fin 128, steaneAuthorized S.val = false →
    ∀ u ∈ steaneMasks, ∀ v ∈ steaneMasks,
      projectedMask (Nat.xor S.val 127) false u ≠
        projectedMask (Nat.xor S.val 127) true v

def seedSubsetMoment (m j k : ℕ) : ℕ :=
  ((List.ofFn (fun i : Fin 7 =>
    m.testBit i.val && (seedPairs i).1.testBit j &&
      (seedPairs i).2.testBit k)).filter id).length % 2

/-- Theorem 13.4: among all subsets of the seven seed pairs, only the
empty and full sets give an alternating moment matrix. -/
def seedUniqueAlternating : Prop :=
  ∀ m : Fin 128,
    ((∀ j k : Fin 7, seedSubsetMoment m.val j.val k.val =
      seedSubsetMoment m.val k.val j.val) ∧
      (∀ j : Fin 7, seedSubsetMoment m.val j.val j.val = 0)) ↔
    m.val = 0 ∨ m.val = 127

end BranchMagic
