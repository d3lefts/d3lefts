import TraceRealization
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace Nightfall.FiniteClassification

variable {I D Z J K : Type*} [Fintype I] [Fintype D] [Fintype Z] [Fintype J]
    [DecidableEq I] [DecidableEq D] [DecidableEq Z]
    [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K]

/-- Rectangular diagonal with positive pivots indexed by I;
Z indexes the zero equality rows and D the free columns. -/
def rectangularDiagonal (d : I → ℕ) : Matrix (I ⊕ Z) (I ⊕ D) ℤ :=
  fun r c => match r,c with
    | .inl i,.inl k => if i = k then (d i : ℤ) else 0
    | _,_ => 0

theorem diagonal_unitLaurent_inl (d : I → ℕ) (y : I ⊕ D → Kˣ) (i : I) :
    unitLaurent (rectangularDiagonal (Z := Z) d) y (Sum.inl i) = (y (Sum.inl i))^d i := by
  unfold unitLaurent
  rw [Finset.prod_eq_single (Sum.inl i)]
  · simp [rectangularDiagonal]
  · rintro (j|j) _ h
    · have hji : i ≠ j := fun e => h (by simp [e])
      simp [rectangularDiagonal,hji]
    · simp [rectangularDiagonal]
  · simp

theorem diagonal_unitLaurent_inr (d : I → ℕ) (y : I ⊕ D → Kˣ) (i : Z) :
    unitLaurent (rectangularDiagonal d) y (Sum.inr i) = 1 := by
  simp [unitLaurent,rectangularDiagonal]

theorem unitLaurent_split (E : Matrix J (I ⊕ D) ℤ) (y : I ⊕ D → Kˣ) (j : J) :
    (unitLaurent E y j : K) =
    (∏ i : I, (y (.inl i) : K)^E j (.inl i)) * ∏ b : D, (y (.inr b) : K)^E j (.inr b) := by
  rw [coe_unitLaurent,Fintype.prod_sum_type]

/-- The exact finite trace-root search decides the original Laurent system
from a checked rectangular integer diagonalization. Zero rows are checked
separately, and the result asserts existence of a witness in the original
unit coordinates, not just abstract feasibility of a signature. -/
theorem certified_torus_trace_decision
    (pb : PowerBasis ℚ K) (coeff : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (coeff i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(coeff i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (A : Matrix (I ⊕ Z) (I ⊕ D) ℤ) (E : Matrix J (I ⊕ D) ℤ)
    (b : I ⊕ Z → Kˣ) (c : J → Kˣ)
    (U Ui : Matrix (I ⊕ Z) (I ⊕ Z) ℤ) (V Vi : Matrix (I ⊕ D) (I ⊕ D) ℤ)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hcert : checkDiagonalCert A (rectangularDiagonal d) U Ui V Vi = true)
    (q : ℕ) (hq : 0 < q)
    (hζ : ∀ i : I, (unitLaurent U b (Sum.inl i) : K)^q = 1)
    (hc : ∀ j, (c j : K)^q = 1) :
    (∃ x : I ⊕ D → Kˣ, unitLaurent A x = b ∧ ∀ j, unitLaurent E x j ≠ c j) ↔
    ((∀ z : Z, unitLaurent U b (Sum.inr z) = 1) ∧
      (diagonalCandidates
        (traceRoots pb.basis (fun i => (pb.dim:ℤ)*(B:ℤ)^i.val) (q*∏ i : I,d i))
        d (fun i => (unitLaurent U b (Sum.inl i) : K)) (fun _ => 1)
        (fun j => (c j : K))
        (fun j i => (E*V) j (Sum.inl i))
        (fun j b => (E*V) j (Sum.inr b))).Nonempty) := by
  rw [checked_cert_unit_torus_iff A _ E b c U Ui V Vi hcert]
  rw [diagonalCandidates_trace_nonempty_iff pb coeff hθ B hB hdom d hd q hq _ hζ _ _
    (fun _ => one_pow _) hc _ _]
  constructor
  · rintro ⟨y,hy,hE⟩
    refine ⟨?_,fun i => (y (Sum.inl i) : K),fun b => (y (Sum.inr b) : K),?_,?_,?_⟩
    · intro z
      rw [← hy,diagonal_unitLaurent_inr]
    · intro i
      rw [← hy,diagonal_unitLaurent_inl,Units.val_pow_eq_pow_val]
    · intro b
      exact (y (Sum.inr b)).ne_zero
    · intro j h
      apply hE j
      apply Units.ext
      rw [unitLaurent_split]
      simpa only [one_mul] using h
  · rintro ⟨hzero,y,x,hy,hx,hE⟩
    have hyn (i : I) : y i ≠ 0 := by
      intro hh
      have h := hy i
      rw [hh,zero_pow (hd i).ne'] at h
      exact (unitLaurent U b (Sum.inl i)).ne_zero h.symm
    let w : I ⊕ D → Kˣ := Sum.elim (fun i => Units.mk0 (y i) (hyn i))
      (fun b => Units.mk0 (x b) (hx b))
    refine ⟨w,?_ ,?_⟩
    · funext j
      rcases j with i|z
      · rw [diagonal_unitLaurent_inl]
        apply Units.ext
        exact hy i
      · exact (diagonal_unitLaurent_inr d w z).trans (hzero z).symm
    · intro j hj
      have h := congrArg (fun a : Kˣ => (a : K)) hj
      rw [unitLaurent_split] at h
      exact hE j (by simpa [w] using h)

#print axioms certified_torus_trace_decision

/-- Raising torsion coordinate values to integer exponents and multiplying
them cannot introduce a new torsion exponent. -/
theorem unitLaurent_preserves_common_order {L M F : Type*} [Fintype L] [Field F]
    (A : Matrix M L ℤ) (b : L → Fˣ) (q : ℕ)
    (hb : ∀ i, (b i:F)^q = 1) (j : M) :
    (unitLaurent A b j : F)^q = 1 := by
  rw [coe_unitLaurent, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  generalize he : A j i = e
  cases e with
  | ofNat n =>
    change ((b i:F) ^ (n:ℤ))^q = 1
    rw [zpow_natCast,pow_right_comm,hb,one_pow]
  | negSucc n => rw [zpow_negSucc,inv_pow,pow_right_comm,hb,one_pow,inv_one]

/-- Same final decision theorem starting with torsion in the original RHS;
the row-operation transport supplies the required torsion bound. -/
theorem certified_torus_trace_decision_from_original_rhs
    (pb : PowerBasis ℚ K) (coeff : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (coeff i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(coeff i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (A : Matrix (I ⊕ Z) (I ⊕ D) ℤ) (E : Matrix J (I ⊕ D) ℤ)
    (b : I ⊕ Z → Kˣ) (c : J → Kˣ)
    (U Ui : Matrix (I ⊕ Z) (I ⊕ Z) ℤ) (V Vi : Matrix (I ⊕ D) (I ⊕ D) ℤ)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hcert : checkDiagonalCert A (rectangularDiagonal d) U Ui V Vi = true)
    (q : ℕ) (hq : 0 < q) (hb : ∀ j, (b j:K)^q = 1)
    (hc : ∀ j, (c j : K)^q = 1) :
    (∃ x : I ⊕ D → Kˣ, unitLaurent A x = b ∧ ∀ j, unitLaurent E x j ≠ c j) ↔
    ((∀ z : Z, unitLaurent U b (Sum.inr z) = 1) ∧
      (diagonalCandidates
        (traceRoots pb.basis (fun i => (pb.dim:ℤ)*(B:ℤ)^i.val) (q*∏ i : I,d i))
        d (fun i => (unitLaurent U b (Sum.inl i) : K)) (fun _ => 1)
        (fun j => (c j : K))
        (fun j i => (E*V) j (Sum.inl i))
        (fun j b => (E*V) j (Sum.inr b))).Nonempty) :=
  certified_torus_trace_decision pb coeff hθ B hB hdom A E b c U Ui V Vi d hd hcert q hq
    (fun i => unitLaurent_preserves_common_order U b q hb (Sum.inl i)) hc

#print axioms certified_torus_trace_decision_from_original_rhs
end Nightfall.FiniteClassification
