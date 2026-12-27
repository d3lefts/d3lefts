import CertifiedRealization
import SupportAssembly

open scoped BigOperators
namespace Nightfall.FiniteClassification

section Ratios

variable {I R J L K : Type*} [Fintype I] [Field K]

/-- The exponent row of a ratio of two monomials on a fixed support. -/
def monomialDifferenceMatrix (α : R → I → ℕ) (left right : J → R) :
    Matrix J I ℤ := fun j i => (α (left j) i : ℤ) - (α (right j) i : ℤ)

/-- Unit-valued monomials on a coordinate support. -/
def supportUnitMonomial (α : R → I → ℕ) (x : I → Kˣ) (r : R) : Kˣ :=
  ∏ i : I, x i ^ α r i

/-- Taking a monomial ratio is exactly an integer Laurent row, not
an approximation or merely a necessary condition. -/
theorem unitLaurent_monomialDifference (α : R → I → ℕ) (left right : J → R)
    (x : I → Kˣ) (j : J) :
    unitLaurent (monomialDifferenceMatrix α left right) x j =
      supportUnitMonomial α x (left j) / supportUnitMonomial α x (right j) := by
  unfold unitLaurent monomialDifferenceMatrix supportUnitMonomial
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [zpow_sub, zpow_natCast, div_eq_mul_inv]

/-- Within-block phase equalities, between-block exclusions (one per
possible torsion phase), and coordinate-inequality exclusions have the same
ratio form. The following equivalence handles all of them simultaneously. -/
theorem monomial_ratio_system_iff_laurent
    (α : R → I → ℕ) (el er : J → R) (xl xr : L → R)
    (b : J → Kˣ) (c : L → Kˣ) :
    (∃ x : I → Kˣ,
      (∀ j, supportUnitMonomial α x (el j) / supportUnitMonomial α x (er j) = b j) ∧
      (∀ l, supportUnitMonomial α x (xl l) / supportUnitMonomial α x (xr l) ≠ c l)) ↔
    (∃ x : I → Kˣ, unitLaurent (monomialDifferenceMatrix α el er) x = b ∧
      (∀ l, unitLaurent (monomialDifferenceMatrix α xl xr) x l ≠ c l)) := by
  constructor
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, ?_, ?_⟩
    · funext j
      rw [unitLaurent_monomialDifference]
      exact hx j
    · intro l
      rw [unitLaurent_monomialDifference]
      exact hne l
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, ?_, ?_⟩
    · intro j
      rw [← unitLaurent_monomialDifference α el er x j]
      exact congrFun hx j
    · intro l
      rw [← unitLaurent_monomialDifference α xl xr x l]
      exact hne l

end Ratios

section Composed

variable {I D Z J R K : Type*} [Fintype I] [Fintype D] [Fintype Z] [Fintype J]
    [DecidableEq I] [DecidableEq D] [DecidableEq Z]
    [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K]

/-- A finite trace search is sound and complete for the original monomial
ratio constraints, using the checked integer diagonal certificate. -/
theorem certified_monomial_signature_decision
    (pb : PowerBasis ℚ K) (coeff : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (coeff i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(coeff i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (α : R → (I ⊕ D) → ℕ) (el er : I ⊕ Z → R) (xl xr : J → R)
    (b : I ⊕ Z → Kˣ) (c : J → Kˣ)
    (U Ui : Matrix (I ⊕ Z) (I ⊕ Z) ℤ) (V Vi : Matrix (I ⊕ D) (I ⊕ D) ℤ)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hcert : checkDiagonalCert (monomialDifferenceMatrix α el er) (rectangularDiagonal d) U Ui V Vi = true)
    (q : ℕ) (hq : 0 < q) (hb : ∀ j, (b j:K)^q = 1)
    (hc : ∀ j, (c j : K)^q = 1) :
    (∃ x : I ⊕ D → Kˣ,
      (∀ j, supportUnitMonomial α x (el j) / supportUnitMonomial α x (er j) = b j) ∧
      (∀ j, supportUnitMonomial α x (xl j) / supportUnitMonomial α x (xr j) ≠ c j)) ↔
    ((∀ z : Z, unitLaurent U b (Sum.inr z) = 1) ∧
      (diagonalCandidates
        (traceRoots pb.basis (fun i => (pb.dim:ℤ)*(B:ℤ)^i.val) (q*∏ i : I,d i))
        d (fun i => (unitLaurent U b (Sum.inl i) : K)) (fun _ => 1)
        (fun j => (c j : K))
        (fun j i => ((monomialDifferenceMatrix α xl xr)*V) j (Sum.inl i))
        (fun j b => ((monomialDifferenceMatrix α xl xr)*V) j (Sum.inr b))).Nonempty) := by
  rw [monomial_ratio_system_iff_laurent α el er xl xr b c]
  exact certified_torus_trace_decision_from_original_rhs pb coeff hθ B hB hdom
    (monomialDifferenceMatrix α el er) (monomialDifferenceMatrix α xl xr)
    b c U Ui V Vi d hd hcert q hq hb hc

end Composed

section Classification

variable {X Y Sig : Type*} [DecidableEq Sig]

/-- If complete signatures decouple realization from exponent residue,
the complete finite no-collision criterion requires no choice of a
globally precomputed witness map. This is the interface to the exact
Laurent realization decision theorem. -/
theorem injective_iff_feasible_residue
    (F : ℕ → X → Y) (q n : ℕ)
    (labels : Finset Sig) (realizes : Sig → X × X → Prop)
    (feasible : Sig → Prop) (bad : ℕ → Sig → Prop)
    (hcover : ∀ xy, ∃ s ∈ labels, realizes s xy)
    (hfeas : ∀ s ∈ labels, feasible s ↔ ∃ xy, realizes s xy)
    (hfactor : ∀ s ∈ labels, ∀ xy, realizes s xy →
      (F n xy.1 = F n xy.2 ∧ xy.1 ≠ xy.2 ↔ bad (n % q) s)) :
    Function.Injective (F n) ↔ ∀ s ∈ labels, ¬ (feasible s ∧ bad (n % q) s) := by
  constructor
  · intro hinj s hs h
    obtain ⟨xy, hr⟩ := (hfeas s hs).mp h.1
    have hc := (hfactor s hs xy hr).mpr h.2
    exact hc.2 (hinj hc.1)
  · intro h x y he
    by_contra hne
    obtain ⟨s, hs, hr⟩ := hcover (x,y)
    have hf : feasible s := (hfeas s hs).mpr ⟨(x,y), hr⟩
    exact h s hs ⟨hf, (hfactor s hs (x,y) hr).mp ⟨he,hne⟩⟩

/-- A bad feasible residue label extracts an actual collision, not just
a formal label. -/
theorem collision_of_feasible_residue
    (F : ℕ → X → Y) (q n : ℕ)
    (labels : Finset Sig) (realizes : Sig → X × X → Prop)
    (feasible : Sig → Prop) (bad : ℕ → Sig → Prop)
    (hfeas : ∀ s ∈ labels, feasible s ↔ ∃ xy, realizes s xy)
    (hfactor : ∀ s ∈ labels, ∀ xy, realizes s xy →
      (F n xy.1 = F n xy.2 ∧ xy.1 ≠ xy.2 ↔ bad (n % q) s))
    (s : Sig) (hs : s ∈ labels) (hf : feasible s) (hb : bad (n % q) s) :
    ∃ x y, F n x = F n y ∧ x ≠ y := by
  obtain ⟨xy, hr⟩ := (hfeas s hs).mp hf
  exact ⟨xy.1, xy.2, (hfactor s hs xy hr).mpr hb⟩

/-- The exact eventual injectivity statement once the uniform factorization
has been proved for all n at or above N. -/
theorem eventual_injectivity_residue
    (F : ℕ → X → Y) (q N n m : ℕ)
    (labels : Finset Sig) (realizes : Sig → X × X → Prop)
    (feasible : Sig → Prop) (bad : ℕ → Sig → Prop)
    (hcover : ∀ xy, ∃ s ∈ labels, realizes s xy)
    (hfeas : ∀ s ∈ labels, feasible s ↔ ∃ xy, realizes s xy)
    (hfactor : ∀ k, N ≤ k → ∀ s ∈ labels, ∀ xy, realizes s xy →
      (F k xy.1 = F k xy.2 ∧ xy.1 ≠ xy.2 ↔ bad (k % q) s))
    (hn : N ≤ n) (hm : N ≤ m) (hr : n % q = m % q) :
    Function.Injective (F n) ↔ Function.Injective (F m) := by
  have h1 := injective_iff_feasible_residue F q n labels realizes feasible bad
    hcover hfeas (hfactor n hn)
  have h2 := injective_iff_feasible_residue F q m labels realizes feasible bad
    hcover hfeas (hfactor m hm)
  rw [h1, h2, hr]

end Classification
#print axioms certified_monomial_signature_decision
#print axioms unitLaurent_monomialDifference
#print axioms monomial_ratio_system_iff_laurent
#print axioms injective_iff_feasible_residue
#print axioms collision_of_feasible_residue
#print axioms eventual_injectivity_residue
end Nightfall.FiniteClassification
