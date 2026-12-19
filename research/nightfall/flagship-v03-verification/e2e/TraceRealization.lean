import CauchyTrace
import DiagonalSearch
import UnitTorusTransport

open scoped BigOperators
open Module
namespace Nightfall.FiniteClassification

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K]

private theorem orderOf_le_candidate_card {S : Finset K} {z : K}
    (hpow : ∀ n : ℕ, z^n ∈ S) : orderOf z ≤ S.card := by
  let f : Fin (orderOf z) → S := fun k => ⟨z^k.val,hpow k.val⟩
  have hf : Function.Injective f := by
    intro m n h
    exact Fin.ext (pow_injOn_Iio_orderOf m.isLt n.isLt (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective f hf

/-- Checked alternative to the cyclotomic bound: the distinct powers
of a torsion element all lie in the complete trace candidate set. -/
theorem orderOf_le_trace_candidates {I : Type*} [Fintype I] [DecidableEq I] (b : Basis I ℚ K)
    (C : I → ℤ) (hb : ∀ i, IsIntegral ℤ (b i))
    (hC : ∀ i (σ : K →ₐ[ℚ] ℂ), (Module.finrank ℚ K : ℝ)*‖σ (b i)‖ ≤ C i)
    (z : K) (hz : IsOfFinOrder z) :
    orderOf z ≤ (traceCandidates b C).card := by
  apply orderOf_le_candidate_card
  intro n
  obtain ⟨m,hm,h⟩ := (hz.pow (n := n)).exists_pow_eq_one
  exact root_mem_traceCandidates b C hb hC _ m hm h

/-- The branch decision composes with the trace enumeration: no
externally supplied complete number-field root list is required. -/
theorem diagonalCandidates_trace_nonempty_iff {I D J : Type*}
    [Fintype I] [Fintype D] [Fintype J] [DecidableEq I]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(c i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (q : ℕ) (hq : 0 < q)
    (ζ : I → K) (hζ : ∀ i, ζ i ^ q = 1)
    (u ω : J → K) (hu : ∀ j, u j ^ q = 1) (hw : ∀ j, ω j ^ q = 1)
    (A : J → I → ℤ) (E : J → D → ℤ) :
    (diagonalCandidates
      (traceRoots pb.basis (fun i => (pb.dim:ℤ)*(B:ℤ)^i.val) (q*∏ i : I,d i))
      d ζ u ω A E).Nonempty ↔
    ∃ y : I → K, ∃ x : D → K, (∀ i, y i ^ d i = ζ i) ∧ (∀ b, x b ≠ 0) ∧
      ∀ j, (u j * (∏ i : I, y i ^ A j i)) * (∏ b : D, x b ^ E j b) ≠ ω j := by
  have hQ : 0 < q*∏ i : I,d i :=
    Nat.mul_pos hq (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (hd i).ne')))
  apply diagonalCandidates_nonempty_iff d hd q hq ζ hζ u ω hu hw A E
  intro z hz
  exact (powerBasis_traceRoots_complete pb c hθ B hB hdom _ hQ z).mpr hz

/-- Boolean checker for the identities the monomial transport actually
uses. Extra inverse directions can also be checked by a producer. -/
def checkDiagonalCert {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A D : Matrix J I ℤ)
    (U Ui : Matrix J J ℤ) (V Vi : Matrix I I ℤ) : Bool :=
  decide (Ui*U = 1 ∧ V*Vi = 1 ∧ (U*A)*V = D)

theorem checked_cert_unit_torus_iff {I J L F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F]
    (A D : Matrix J I ℤ) (E : Matrix L I ℤ) (b : J → Fˣ) (c : L → Fˣ)
    (U Ui : Matrix J J ℤ) (V Vi : Matrix I I ℤ)
    (h : checkDiagonalCert A D U Ui V Vi = true) :
    (∃ x : I → Fˣ, unitLaurent A x = b ∧ ∀ l, unitLaurent E x l ≠ c l) ↔
    (∃ y : I → Fˣ, unitLaurent D y = unitLaurent U b ∧
      ∀ l, unitLaurent (E*V) y l ≠ c l) := by
  have hh : Ui*U = 1 ∧ V*Vi = 1 ∧ (U*A)*V = D := of_decide_eq_true h
  simpa only [hh.2.2] using unit_torus_matrix_transport_iff A E b c U Ui V Vi hh.1 hh.2.1

#print axioms orderOf_le_trace_candidates
#print axioms diagonalCandidates_trace_nonempty_iff
#print axioms checked_cert_unit_torus_iff

/-- Executable bounded-order predicate on a supplied finite candidate set. -/
def boundedTorsionFilter (S : Finset K) : Finset K :=
  S.filter fun z => ((Finset.Icc 1 S.card).filter fun n => z^n = 1).Nonempty

theorem mem_traceTorsionFilter_iff {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (C : I → ℤ) (hb : ∀ i, IsIntegral ℤ (b i))
    (hC : ∀ i (σ : K →ₐ[ℚ] ℂ), (Module.finrank ℚ K : ℝ)*‖σ (b i)‖ ≤ C i)
    (z : K) :
    z ∈ boundedTorsionFilter (traceCandidates b C) ↔ IsOfFinOrder z := by
  simp only [boundedTorsionFilter, Finset.mem_filter,Finset.Nonempty]
  constructor
  · rintro ⟨_,n,hn,hp⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,(Finset.mem_Icc.mp hn).1,hp⟩
  · intro h
    obtain ⟨n,hn,hp⟩ := h.exists_pow_eq_one
    refine ⟨root_mem_traceCandidates b C hb hC z n hn hp, orderOf z, ?_, pow_orderOf_eq_one z⟩
    exact Finset.mem_Icc.mpr ⟨h.orderOf_pos,orderOf_le_trace_candidates b C hb hC z h⟩

#print axioms mem_traceTorsionFilter_iff

/-- A universal common order bound can itself be read off from the finite
box. An implementation may instead take the lcm of the small tested orders. -/
theorem torsion_pow_trace_card_factorial {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I ℚ K) (C : I → ℤ) (hb : ∀ i, IsIntegral ℤ (b i))
    (hC : ∀ i (σ : K →ₐ[ℚ] ℂ), (Module.finrank ℚ K : ℝ)*‖σ (b i)‖ ≤ C i)
    (z : K) (hz : IsOfFinOrder z) :
    z ^ (traceCandidates b C).card.factorial = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Nat.dvd_factorial hz.orderOf_pos (orderOf_le_trace_candidates b C hb hC z hz)

#print axioms torsion_pow_trace_card_factorial
end Nightfall.FiniteClassification
