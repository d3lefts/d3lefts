import Mathlib

namespace Nightfall.GeometryBeforeCoherence

-- The information coordinates of [3,2,2]^⊗L. This recursive representation
-- indexes the 2^L free binary entries, not the 3^L physical sites.
def Word : ℕ → Type
  | 0 => ZMod 2
  | n+1 => Word n × Word n

def zero : (n : ℕ) → Word n
  | 0 => 0
  | n+1 => (zero n, zero n)

def add : (n : ℕ) → Word n → Word n → Word n
  | 0, a, b => a+b
  | n+1, (a,b), (c,d) => (add n a c, add n b d)

-- Physical sites, in prefix/suffix order.
def Site : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 3 × Site n

instance siteFintype (n : ℕ) : Fintype (Site n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    change Fintype (Fin 3 × Site n)
    letI := ih
    infer_instance

-- The actual evaluation code: the third physical block is the binary sum.
def eval : (n : ℕ) → Word n → Site n → ZMod 2
  | 0, a, _ => a
  | n+1, (a,b), (i,s) =>
    if i = 0 then eval n a s else if i = 1 then eval n b s else eval n (add n a b) s

def weight : (n : ℕ) → Word n → ℕ
  | 0, a => if a = 0 then 0 else 1
  | n+1, (a,b) => weight n a+weight n b+weight n (add n a b)

-- Coordinate Hamming weight of the actual length-3^L evaluated array.
noncomputable def physicalWeight (n : ℕ) (w : Word n) : ℕ :=
  ∑ s : Site n, if eval n w s = 0 then 0 else 1

def basisWord : (n : ℕ) → Word n
  | 0 => 1
  | n+1 => (basisWord n, zero n)

def SharpDistance : Prop :=
  (∀ n (a : Word n), a ≠ zero n → 2^n ≤ physicalWeight n a) ∧
  (∀ n, physicalWeight n (basisWord n) = 2^n)

end Nightfall.GeometryBeforeCoherence
