import GEFaithfulMeasurement
namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Paired (I J : Type*) (n : ℕ) := (Fin n → I) × (Fin n → J)

def splitSite {n : ℕ} (x : Paired I J (n+1)) : (I × J) × Paired I J n :=
  ((x.1 0, x.2 0), (fun i => x.1 i.succ, fun i => x.2 i.succ))

theorem splitSite_injective (n : ℕ) : Function.Injective (@splitSite I J n) := by
  intro x y h
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun z : (I × J) × Paired I J n => z.1.1) h
    · exact congrArg (fun z : (I × J) × Paired I J n => z.2.1 j) h
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg (fun z : (I × J) × Paired I J n => z.1.2) h
    · exact congrArg (fun z : (I × J) × Paired I J n => z.2.2 j) h

def tensorCopies (ρ : Matrix (I × J) (I × J) ℂ) :
    (n : ℕ) → Matrix (Paired I J n) (Paired I J n) ℂ
  | 0 => 1
  | n+1 => (ρ ⊗ₖ tensorCopies ρ n).submatrix splitSite splitSite

theorem tensorCopies_posDef {ρ : Matrix (I × J) (I × J) ℂ} (hr : ρ.PosDef) :
    ∀ n, (tensorCopies ρ n).PosDef
  | 0 => Matrix.PosDef.one
  | n+1 => (hr.kronecker (tensorCopies_posDef hr n)).submatrix (splitSite_injective n)

theorem normalized_active {D X : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype X] (E : X → Matrix D D ℂ) (h : ∑ x, E x = 1) : ∃ x, E x ≠ 0 := by
  by_contra! hz
  simp [hz] at h

theorem zero_error_all_copies [Nonempty I] [Nonempty J] (n : ℕ)
    {ρ : Matrix (I × J) (I × J) ℂ} (hr : ρ.PosDef)
    {X Y K : Type*} [Fintype X] [Fintype Y]
    (E : X → Matrix (Fin n → I) (Fin n → I) ℂ)
    (F : Y → Matrix (Fin n → J) (Fin n → J) ℂ) (a : X → K) (b : Y → K)
    (hE : ∀ x, (E x).PosSemidef) (hF : ∀ y, (F y).PosSemidef)
    (e : ∑ x, E x = 1) (f : ∑ y, F y = 1)
    (agree : ∀ x y, 0 < (tensorCopies ρ n * (E x ⊗ₖ F y)).trace → a x = b y) :
    ∃ k, (∀ x, E x ≠ 0 → a x = k) ∧ (∀ y, F y ≠ 0 → b y = k) :=
  perfect_keys_constant E F a b (tensorCopies_posDef hr n) hE hF
    (normalized_active E e) (normalized_active F f) agree
end
end Nightfall.GEv6.FullRank
