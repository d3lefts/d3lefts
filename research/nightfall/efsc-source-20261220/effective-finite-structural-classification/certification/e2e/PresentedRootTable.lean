import ExactCosetAssembly
import Mathlib.Data.Nat.Find

open scoped BigOperators Matrix
open Module
namespace Nightfall.FiniteClassification

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [DecidableEq K]

def unitCandidates {K : Type*} [Field K] [DecidableEq K] (S : Finset K) : Finset Kˣ :=
  (S.attach.filter (fun w => w.val ≠ 0)).image
    (fun w => if h : w.val ≠ 0 then Units.mk0 w.val h else 1)

theorem mem_unitCandidates {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (u : Kˣ) : u ∈ unitCandidates S ↔ (u : K) ∈ S := by
  unfold unitCandidates
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hn := (Finset.mem_filter.mp hw).2
    rw [dif_pos hn]
    exact w.property
  · intro hu
    refine ⟨⟨(u : K),hu⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, u.ne_zero⟩, ?_⟩
    rw [dif_pos u.ne_zero]
    exact Units.ext rfl

/-- The integer domination test is computed over the rationals. -/
def dominates {d : ℕ} (c : Fin d → ℤ) (B : ℕ) : Prop :=
  0 < B ∧ (∑ i : Fin d, |(c i : ℚ)| * (B:ℚ)^i.val) ≤ (B:ℚ)^d

instance dominatesDecidable {d : ℕ} (c : Fin d → ℤ) : DecidablePred (dominates c) := by
  intro B
  unfold dominates
  infer_instance

theorem dominates_real {d : ℕ} (c : Fin d → ℤ) (B : ℕ) :
    dominates c B ↔ 0 < B ∧
      (∑ i : Fin d, |(c i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^d := by
  unfold dominates
  constructor
  · rintro ⟨hB,hc⟩
    exact ⟨hB,by exact_mod_cast hc⟩
  · rintro ⟨hB,hc⟩
    exact ⟨hB,by exact_mod_cast hc⟩

theorem exists_dominates {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) :
    ∃ B, dominates c B := by
  obtain ⟨B,hB,h⟩ := exists_integral_dominance_bound hd c
  exact ⟨B,(dominates_real c B).mpr ⟨hB,h⟩⟩

def findDominatingBound {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) :
    {B // dominates c B} :=
  ⟨Nat.find (exists_dominates hd c),Nat.find_spec (exists_dominates hd c)⟩

/-- Reconstruct, filter by a power equation, then lift nonzero values to units.
    All operations in this definition use the explicit coordinate data. -/
def presentedRootTable {d : ℕ} (powers : Fin d → K) (B : ℕ)
    (M : Matrix (Fin d) (Fin d) ℚ) (Q : ℕ) : Finset Kˣ :=
  unitCandidates ((traceCandidatesByInverse powers
    (fun i => (d : ℤ)*(B : ℤ)^i.val) M).filter (fun x => x^Q = 1))

theorem presentedRootTable_complete (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) (hm : M * traceGram pb.basis = 1)
    (Q : ℕ) (hQ : 0 < Q) (u : Kˣ) :
    u ∈ presentedRootTable pb.basis (findDominatingBound pb.dim_pos c).val M Q ↔
      u ^ Q = 1 := by
  let B := (findDominatingBound pb.dim_pos c).val
  have hB := (dominates_real c B).mp (findDominatingBound pb.dim_pos c).property
  change u ∈ presentedRootTable pb.basis B M Q ↔ _
  unfold presentedRootTable
  rw [traceCandidatesByInverse_eq pb.basis _ M hm]
  change u ∈ unitCandidates (traceRoots pb.basis _ Q) ↔ _
  rw [mem_unitCandidates, powerBasis_traceRoots_complete pb c hθ B hB.1 hB.2 Q hQ]
  constructor
  · intro h
    exact Units.ext h
  · intro h
    exact congrArg (fun v : Kˣ => (v : K)) h

/-- A certified universal exponent computed without requiring a torsion
    group from the user or invoking a roots-of-unity oracle. -/
def presentedUniversalOrder {d : ℕ} (powers : Fin d → K) (B : ℕ)
    (M : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  (traceCandidatesByInverse powers (fun i => (d : ℤ)*(B : ℤ)^i.val) M).card.factorial

theorem presentedUniversalOrder_complete (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) (hm : M * traceGram pb.basis = 1)
    (u : Kˣ) (hu : IsOfFinOrder u) :
    u ^ presentedUniversalOrder pb.basis (findDominatingBound pb.dim_pos c).val M = 1 := by
  let B := (findDominatingBound pb.dim_pos c).val
  let C : Fin pb.dim → ℤ := fun i => (pb.dim : ℤ)*(B : ℤ)^i.val
  let S := traceCandidatesByInverse pb.basis C M
  have hB := (dominates_real c B).mp (findDominatingBound pb.dim_pos c).property
  have hp (k : ℕ) : ((u : K)^k) ∈ S := by
    obtain ⟨l,hl,hk⟩ := (hu.pow (n := k)).exists_pow_eq_one
    have hh := congrArg (fun v : Kˣ => (v : K)) hk
    have ht := (powerBasis_traceRoots_complete pb c hθ B hB.1 hB.2 l hl _).mpr
      (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hh)
    rw [show S = traceCandidates pb.basis C from traceCandidatesByInverse_eq pb.basis C M hm]
    exact (Finset.mem_filter.mp ht).1
  let f : Fin (orderOf u) → S := fun i => ⟨(u : K)^i.val,hp i.val⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf i.isLt j.isLt
    apply Units.ext
    exact congrArg Subtype.val h
  have hs : orderOf u ≤ S.card := by
    simpa using Fintype.card_le_of_injective f hf
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hu.orderOf_pos hs)

/-- Exact torsion order: cardinal of the complete computed root table. -/
def presentedTorsionCard {d : ℕ} (powers : Fin d → K) (B : ℕ)
    (M : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  (presentedRootTable powers B M (presentedUniversalOrder powers B M)).card

theorem presentedTorsionCard_annihilates (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) (hm : M * traceGram pb.basis = 1)
    (u : Kˣ) :
    IsOfFinOrder u ↔
      u ^ presentedTorsionCard pb.basis (findDominatingBound pb.dim_pos c).val M = 1 := by
  let B := (findDominatingBound pb.dim_pos c).val
  let Q := presentedUniversalOrder pb.basis B M
  have hQ : 0 < Q := Nat.factorial_pos _
  have hB := (dominates_real c B).mp (findDominatingBound pb.dim_pos c).property
  have ht : presentedRootTable pb.basis B M Q = unitTraceRoots pb B Q := by
    ext w
    rw [presentedRootTable_complete pb c hθ M hm Q hQ,
      mem_unitTraceRoots pb c hθ B hB.1 hB.2 Q hQ]
  change IsOfFinOrder u ↔ u ^ (presentedRootTable pb.basis B M Q).card = 1
  rw [ht]
  exact unitTraceRoots_card_annihilates pb c hθ B hB.1 hB.2 Q hQ
    (presentedUniversalOrder_complete pb c hθ M hm) u

theorem presentedTorsionCard_pos (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) (hm : M * traceGram pb.basis = 1) :
    0 < presentedTorsionCard pb.basis (findDominatingBound pb.dim_pos c).val M := by
  apply Finset.card_pos.mpr
  refine ⟨1,?_⟩
  exact (presentedRootTable_complete pb c hθ M hm _ (Nat.factorial_pos _) _).mpr (one_pow _)

#print axioms findDominatingBound
#print axioms presentedRootTable_complete
#print axioms presentedUniversalOrder_complete
#print axioms presentedTorsionCard_annihilates
#print axioms presentedTorsionCard_pos
end Nightfall.FiniteClassification
