import ObservationCapacity

/-!
Concrete operational model for the flagship. Definitions are separated from
proved algebraic candidates. No theorem that assumes the flagship equality.
No compiler run performed. The open analytic obligations are in PLAN.md.
-/
namespace Nightfall.ObservationCapacity.Operational

open scoped BigOperators
open Nightfall.ObservationCapacity

section Classical

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  normalized : (∑ x, mass x) = 1

noncomputable def shannon {X : Type*} [Fintype X] (p : Law X) : ℝ :=
  -(∑ x, p.mass x * Real.log (p.mass x)) / Real.log 2

theorem exists_positive {X : Type*} [Fintype X] (p : Law X) :
    ∃ x, 0 < p.mass x := by
  by_contra h
  push_neg at h
  have hz : ∀ x, p.mass x = 0 := fun x => le_antisymm (h x) (p.nonneg x)
  have ht := p.normalized
  simp [hz] at ht

variable {A B H : Type*} [Fintype A] [Fintype B] [Fintype H]
  [DecidableEq H] [AddCommGroup H]

def IsProduct (p : Law (A × B)) : Prop :=
  ∃ (a : Law A) (b : Law B), ∀ x, p.mass x = a.mass x.1 * b.mass x.2

def SumSupported (f : A → H) (g : B → H) (y : H)
    (p : Law (A × B)) : Prop :=
  ∀ x, p.mass x > 0 → f x.1 + g x.2 = y

structure ProductEnsemble (p : Law (A × B)) where
  n : ℕ
  w : Fin n → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_total : (∑ i, w i) = 1
  component : Fin n → Law (A × B)
  product : ∀ i, IsProduct (component i)
  realizes : ∀ x, p.mass x = ∑ i, w i * (component i).mass x

noncomputable def ProductEnsemble.cost {p : Law (A × B)} (e : ProductEnsemble p) : ℝ :=
  shannon p - ∑ i, e.w i * shannon (e.component i)

/-- Actual multivariate-Wyner specialization for two blocks. Point-mass
ensembles ensure feasibility, to be established in the bridge. -/
noncomputable def wyner (p : Law (A × B)) : ℝ :=
  sInf (Set.range (fun e : ProductEnsemble p => e.cost))

theorem component_supported {p : Law (A × B)} (e : ProductEnsemble p)
    (f : A → H) (g : B → H) (y : H) (hp : SumSupported f g y p)
    (i : Fin e.n) (hi : 0 < e.w i) :
    SumSupported f g y (e.component i) := by
  intro x hx
  apply hp x
  rw [e.realizes]
  have hle : e.w i * (e.component i).mass x ≤
      ∑ j, e.w j * (e.component j).mass x :=
    Finset.single_le_sum
      (fun j _ => mul_nonneg (e.w_nonneg j) ((e.component j).nonneg x))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_pos hi hx) hle

/-- Every nonzero product component in a sum fiber determines both images. -/
theorem product_images_constant (p : Law (A × B))
    (f : A → H) (g : B → H) (y : H)
    (hprod : IsProduct p) (hs : SumSupported f g y p) :
    ∃ a0 b0, ∀ x, p.mass x > 0 → f x.1 = a0 ∧ g x.2 = b0 := by
  obtain ⟨a, b, hab⟩ := hprod
  obtain ⟨a0, ha0⟩ := exists_positive a
  obtain ⟨b0, hb0⟩ := exists_positive b
  refine ⟨f a0, g b0, ?_⟩
  intro x hx
  rw [hab] at hx
  have ha : 0 < a.mass x.1 := by
    by_contra h
    have he : a.mass x.1 = 0 := le_antisymm (le_of_not_gt h) (a.nonneg _)
    simp [he] at hx
  have hb : 0 < b.mass x.2 := by
    by_contra h
    have he : b.mass x.2 = 0 := le_antisymm (le_of_not_gt h) (b.nonneg _)
    simp [he] at hx
  have hrect : ∀ u ∈ {u | 0 < a.mass u}, ∀ v ∈ {v | 0 < b.mass v},
      f u + g v = y := by
    intro u hu v hv
    apply hs (u,v)
    rw [hab]
    exact mul_pos hu hv
  exact rectangle_constant f g _ _ y hrect ha ha0 hb hb0

def outcomeMass (p : Law (A × B)) (f : A → H) (g : B → H) (y : H) : ℝ :=
  ∑ x, if f x.1 + g x.2 = y then p.mass x else 0

theorem outcomeMass_nonneg (p : Law (A × B)) (f : A → H) (g : B → H)
    (y : H) : 0 ≤ outcomeMass p f g y := by
  unfold outcomeMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact p.nonneg x
  · exact le_rfl

noncomputable def posterior (p : Law (A × B)) (f : A → H) (g : B → H)
    (y : H) (hy : 0 < outcomeMass p f g y) : Law (A × B) where
  mass x := (if f x.1 + g x.2 = y then p.mass x else 0) / outcomeMass p f g y
  nonneg x := by
    apply div_nonneg _ (le_of_lt hy)
    split_ifs
    · exact p.nonneg x
    · exact le_rfl
  normalized := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hy)

theorem posterior_supported (p : Law (A × B)) (f : A → H) (g : B → H)
    (y : H) (hy : 0 < outcomeMass p f g y) :
    SumSupported f g y (posterior p f g y hy) := by
  intro x hx
  by_contra h
  simp [posterior, h] at hx

noncomputable def posteriorAverage (p : Law (A × B)) (f : A → H) (g : B → H) : ℝ :=
  ∑ y, if hy : 0 < outcomeMass p f g y then
    outcomeMass p f g y * wyner (posterior p f g y hy) else 0

noncomputable def classicalCapacity (f : A → H) (g : B → H) : ℝ :=
  sSup (Set.range (fun p : Law (A × B) => posteriorAverage p f g - wyner p))

end Classical

section Quantum

/-- Explicit matrix-entry representation, with finite trace and positivity.
No imported physical semantics are hidden in these definitions. -/
abbrev Mat (X Y : Type*) := X → Y → ℂ

def IsDensity {X : Type*} [Fintype X] (r : Mat X X) : Prop :=
  (∀ x y, r x y = star (r y x)) ∧
  (∀ v : X → ℂ, 0 ≤ (∑ x, ∑ y, star (v x) * r x y * v y).re) ∧
  (∑ x, r x x) = 1

def IsUnitVector {X : Type*} [Fintype X] (v : X → ℂ) : Prop :=
  (∑ x, v x * star (v x)) = 1

def pureMatrix {X : Type*} (v : X → ℂ) : Mat X X :=
  fun x y => v x * star (v y)

/-- Spectral decomposition predicate for actual matrices, orthonormal
columns, nonnegative eigenvalues. -/
def Spectrum {X : Type*} [Fintype X] [DecidableEq X]
    (r : Mat X X) (λs : X → ℝ) : Prop :=
  (∀ x, 0 ≤ λs x) ∧ ∃ u : Mat X X,
    (∀ i j, (∑ x, star (u x i) * u x j) = if i = j then 1 else 0) ∧
    (∀ x y, r x y = ∑ i, u x i * (λs i : ℂ) * star (u y i))

noncomputable def spectralEntropy {X : Type*} [Fintype X] [DecidableEq X]
    (r : Mat X X) : ℝ :=
  sInf {e | ∃ λs : X → ℝ, Spectrum r λs ∧
    e = -(∑ i, λs i * Real.log (λs i)) / Real.log 2}

def partialTraceRight {A B : Type*} [Fintype B]
    (r : Mat (A × B) (A × B)) : Mat A A :=
  fun a a' => ∑ b, r (a,b) (a',b)

noncomputable def pureEnt {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (v : A × B → ℂ) : ℝ :=
  spectralEntropy (partialTraceRight (pureMatrix v))

structure PureEnsemble {A B : Type*} [Fintype A] [Fintype B]
    (r : Mat (A × B) (A × B)) where
  n : ℕ
  w : Fin n → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_total : (∑ i, w i) = 1
  vector : Fin n → A × B → ℂ
  unit : ∀ i, IsUnitVector (vector i)
  realizes : ∀ x y, r x y = ∑ i, (w i : ℂ) * pureMatrix (vector i) x y

noncomputable def formation {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (r : Mat (A × B) (A × B)) : ℝ :=
  sInf (Set.range (fun e : PureEnsemble r => ∑ i, e.w i * pureEnt (e.vector i)))

/-- Exact selective sum-observation matrix map, retaining coherences
between distinct basis vectors in the same fiber. -/
def luders {A B H : Type*} [AddCommGroup H] [DecidableEq H]
    (f : A → H) (g : B → H) (y : H)
    (r : Mat (A × B) (A × B)) : Mat (A × B) (A × B) :=
  fun x x' => if f x.1 + g x.2 = y ∧ f x'.1 + g x'.2 = y then r x x' else 0

def traceReal {X : Type*} [Fintype X] (r : Mat X X) : ℝ :=
  (∑ x, r x x).re

def normalize {X : Type*} (r : Mat X X) (p : ℝ) : Mat X X :=
  fun x y => r x y / (p : ℂ)

noncomputable def quantumAverage {A B H : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype H] [AddCommGroup H] [DecidableEq H]
    (f : A → H) (g : B → H) (r : Mat (A × B) (A × B)) : ℝ :=
  ∑ y, if 0 < traceReal (luders f g y r) then
    traceReal (luders f g y r) *
      formation (normalize (luders f g y r) (traceReal (luders f g y r))) else 0

noncomputable def quantumCapacity {A B H : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype H] [AddCommGroup H] [DecidableEq H]
    (f : A → H) (g : B → H) : ℝ :=
  sSup {v | ∃ r : Mat (A × B) (A × B), IsDensity r ∧
    v = quantumAverage f g r - formation r}

/-- Matrix product and adjoint are written as entry sums for stable
interface between the meter certificate and eventual LOCC semantics. -/
def sandwich {X Y : Type*} [Fintype X] (k : Mat Y X) (r : Mat X X) : Mat Y Y :=
  fun y y' => ∑ x, ∑ x', k y x * r x x' * star (k y' x')

def CompleteKraus {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (K : Fin n → Mat X X) : Prop :=
  ∀ x x', (∑ i, ∑ y, star (K i y x) * K i y x') = if x = x' then 1 else 0

/-- Finite exact LOCC tree with local dimensions fixed by preallocation.
A leaf announces a classical outcome. Every branch records all outcomes
of the preceding complete local instrument. -/
inductive Protocol (A B Y : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  | leaf (y : Y)
  | alice (n : ℕ) (K : Fin n → Mat A A) (h : CompleteKraus n K)
      (next : Fin n → Protocol A B Y)
  | bob (n : ℕ) (K : Fin n → Mat B B) (h : CompleteKraus n K)
      (next : Fin n → Protocol A B Y)

def liftAlice {A B : Type*} [DecidableEq B] (K : Mat A A) : Mat (A × B) (A × B) :=
  fun x x' => if x.2 = x'.2 then K x.1 x'.1 else 0

def liftBob {A B : Type*} [DecidableEq A] (K : Mat B B) : Mat (A × B) (A × B) :=
  fun x x' => if x.1 = x'.1 then K x.2 x'.2 else 0

/-- Evaluate a selective branch of the LOCC tree, summing hidden transcript
outcomes. Completeness is built into the nodes, not into a cost premise. -/
def Protocol.run {A B Y : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [DecidableEq Y] (P : Protocol A B Y) (y : Y)
    (r : Mat (A × B) (A × B)) : Mat (A × B) (A × B) :=
  match P with
  | .leaf z => fun x x' => if z = y then r x x' else 0
  | .alice _ K _ next => fun x x' =>
      ∑ i, (next i).run y (sandwich (liftAlice (K i)) r) x x'
  | .bob _ K _ next => fun x x' =>
      ∑ i, (next i).run y (sandwich (liftBob (K i)) r) x x'

/-- Tensor in an entangled meter on local ancillas, respecting lab grouping. -/
def attach {A B U V : Type*}
    (r : Mat (A × B) (A × B)) (v : U × V → ℂ) :
    Mat ((A × U) × (B × V)) ((A × U) × (B × V)) :=
  fun x x' => r (x.1.1,x.2.1) (x'.1.1,x'.2.1) *
    pureMatrix v (x.1.2,x.2.2) (x'.1.2,x'.2.2)

def discardMeters {A B U V : Type*} [Fintype U] [Fintype V]
    (r : Mat ((A × U) × (B × V)) ((A × U) × (B × V))) :
    Mat (A × B) (A × B) :=
  fun x x' => ∑ u, ∑ v, r ((x.1,u),(x.2,v)) ((x'.1,u),(x'.2,v))

def Implements {A B H U V : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [AddCommGroup H] [DecidableEq H]
    (f : A → H) (g : B → H) (v : U × V → ℂ)
    (P : Protocol (A × U) (B × V) H) : Prop :=
  ∀ r, IsDensity r → ∀ y, discardMeters (P.run y (attach r v)) = luders f g y r

/-- Candidate actual resource cost: infimum over arbitrary finite pure
shared meters and complete finite-round LOCC protocols. -/
noncomputable def measurementCost {A B H : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [AddCommGroup H] [DecidableEq H]
    (f : A → H) (g : B → H) : ℝ :=
  sInf {c | ∃ m n : ℕ, ∃ v : Fin m × Fin n → ℂ,
    IsUnitVector v ∧
    (∃ P : Protocol (A × Fin m) (B × Fin n) H, Implements f g v P) ∧
    c = pureEnt v}

/-- Exact intended terminal proposition, NOT a theorem yet. All three
optimizations are concrete above; no caller-supplied optimality values. -/
def FlagshipStatement {A B H : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [AddCommGroup B] [Fintype H] [DecidableEq H]
    [AddCommGroup H] (f : A →+ H) (g : B →+ H) : Prop :=
  let value := Real.log (Nat.card (f.range ⊓ g.range : AddSubgroup H) : ℝ) / Real.log 2
  classicalCapacity f g = value ∧ quantumCapacity f g = value ∧ measurementCost f g = value

end Quantum

#print axioms exists_positive
#print axioms component_supported
#print axioms product_images_constant
#print axioms posterior_supported

end Nightfall.ObservationCapacity.Operational
