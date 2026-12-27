import CertifiedRealization
import TraceGramInverse
import PoweredCosets

open scoped BigOperators Matrix
open Module
namespace Nightfall.FiniteClassification

variable {K I D Z : Type*} [Field K]
  [Fintype I] [Fintype D] [Fintype Z] [DecidableEq I] [DecidableEq D] [DecidableEq Z]

theorem unitLaurent_mul {J L M : Type*} [Fintype J] [Fintype L]
    (A : Matrix M J ℤ) (B : Matrix J L ℤ) (x : L → Kˣ) :
    unitLaurent (A * B) x = unitLaurent A (unitLaurent B x) := by
  funext m
  simp only [← intMatrixAct_toMul]
  rw [intMatrixAct_mul]
  congr 1

theorem unitLaurent_one {J : Type*} [Fintype J] [DecidableEq J] (x : J → Kˣ) :
    unitLaurent (1 : Matrix J J ℤ) x = x := by
  funext j
  rw [← intMatrixAct_toMul, intMatrixAct_one]
  rfl

theorem unitLaurent_pow {J L : Type*} [Fintype L] (A : Matrix J L ℤ) (x : L → Kˣ)
    (n : ℕ) :
    unitLaurent A (fun i => x i ^ n) = fun j => (unitLaurent A x j)^n := by
  funext j
  unfold unitLaurent
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  change (x i ^ n) ^ A j i = (x i ^ A j i)^n
  calc
    (x i ^ n) ^ A j i = x i ^ ((n : ℤ) * A j i) := by rw [zpow_mul, zpow_natCast]
    _ = x i ^ (A j i * (n : ℤ)) := by rw [mul_comm]
    _ = _ := by rw [zpow_mul, zpow_natCast]

/-- Pointwise transport, not just equivalence of existence. -/
theorem unitLaurent_equation_transport {J L : Type*}
    [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    (A : Matrix J L ℤ) (U Ui : Matrix J J ℤ) (V Vi : Matrix L L ℤ)
    (hu : Ui * U = 1) (hv : V * Vi = 1)
    (b : J → Kˣ) (x : L → Kˣ) :
    unitLaurent A x = b ↔
      unitLaurent ((U*A)*V) (unitLaurent Vi x) = unitLaurent U b := by
  rw [unitLaurent_mul, ← unitLaurent_mul V Vi, hv, unitLaurent_one, unitLaurent_mul]
  constructor
  · intro h
    rw [h]
  · intro h
    have hh := congrArg (unitLaurent Ui) h
    simpa only [← unitLaurent_mul Ui U, hu, unitLaurent_one] using hh

theorem unitLaurent_rectDiag_eq_iff [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K] (d : I → ℕ) (b : I ⊕ Z → Kˣ) (y : I ⊕ D → Kˣ) :
    unitLaurent (rectangularDiagonal d) y = b ↔
      (∀ z, b (Sum.inr z) = 1) ∧ ∀ i, y (Sum.inl i) ^ d i = b (Sum.inl i) := by
  constructor
  · intro h
    constructor
    · intro z
      rw [← h, diagonal_unitLaurent_inr]
    · intro i
      rw [← h, diagonal_unitLaurent_inl]
  · rintro ⟨hz,hi⟩
    funext r
    rcases r with i|z
    · rw [diagonal_unitLaurent_inl, hi]
    · rw [diagonal_unitLaurent_inr, hz]

/-- The parametrization of the free variables after fixing a diagonal root tuple. -/
def decodedCoset (V : Matrix (I ⊕ D) (I ⊕ D) ℤ) (v : I → Kˣ) (x : D → Kˣ) :
    I ⊕ D → Kˣ := unitLaurent V (Sum.elim v x)

theorem decodedCoset_as_param (V : Matrix (I ⊕ D) (I ⊕ D) ℤ)
    (v : I → Kˣ) (x : D → Kˣ) :
    (fun j => (decodedCoset V v x j : K)) =
      Nightfall.PoweredClosure.param
        (fun j => ∏ i : I, ((v i ^ V j (.inl i) : Kˣ) : K))
        (fun j k => V j (.inr k)) x := by
  funext j
  simp only [decodedCoset, unitLaurent, Fintype.prod_sum_type,
    Units.val_mul, Sum.elim_inl, Sum.elim_inr,
    Nightfall.PoweredClosure.param]
  simp only [← Units.coeHom_apply, map_prod]

section FiniteRoots

variable [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K]

/-- Executable reconstruction when the rational inverse Gram matrix and
    field operations are provided. It never computes a trace-dual basis. -/
def traceCandidatesByInverse {P : Type*} [Fintype P] [DecidableEq P]
    (powers : P → K) (C : P → ℤ) (M : Matrix P P ℚ) : Finset K :=
  (traceBox C).image (fun t =>
    ∑ i : P, (M *ᵥ (fun j => (t j : ℚ))) i • powers i)

theorem traceCandidatesByInverse_eq {P : Type*} [Fintype P] [DecidableEq P]
    (b : Basis P ℚ K) (C : P → ℤ) (M : Matrix P P ℚ) (h : M * traceGram b = 1) :
    traceCandidatesByInverse b C M = traceCandidates b C := by
  unfold traceCandidatesByInverse traceCandidates
  congr 1
  funext t
  have e := traceCandidate_repr_from_checked_inverse b M h t
  rw [← e, b.sum_repr]

noncomputable def unitTraceRoots (pb : PowerBasis ℚ K) (B Q : ℕ) : Finset Kˣ :=
  ((traceRoots pb.basis (fun i => (pb.dim : ℤ)*(B : ℤ)^i.val) Q).attach.filter
     (fun u => u.val ≠ 0)).image
       (fun u => if h : u.val ≠ 0 then Units.mk0 u.val h else 1)

theorem mem_unitTraceRoots (pb : PowerBasis ℚ K) (coeff : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (coeff i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(coeff i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (Q : ℕ) (hQ : 0 < Q) (v : Kˣ) :
    v ∈ unitTraceRoots pb B Q ↔ v ^ Q = 1 := by
  unfold unitTraceRoots
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hn := (Finset.mem_filter.mp hw).2
    rw [dif_pos hn]
    apply Units.ext
    exact (powerBasis_traceRoots_complete pb coeff hθ B hB hdom Q hQ w.val).mp w.property
  · intro hv
    have h := congrArg (fun u : Kˣ => (u : K)) hv
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    refine ⟨⟨(v : K), (powerBasis_traceRoots_complete pb coeff hθ B hB hdom Q hQ _).mpr h⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, v.ne_zero⟩
    · rw [dif_pos v.ne_zero]
      apply Units.ext
      rfl

/-- Effectively enumerate q from any certified exhaustive torsion exponent.
    Lagrange then verifies that this exact cardinal, not just a multiple,
    annihilates the entire torsion group. -/
theorem unitTraceRoots_card_annihilates (pb : PowerBasis ℚ K) (coeff : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (coeff i : K)*pb.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin pb.dim, |(coeff i : ℝ)| * (B:ℝ)^i.val) ≤ (B:ℝ)^pb.dim)
    (Q : ℕ) (hQ : 0 < Q)
    (hcomplete : ∀ v : Kˣ, IsOfFinOrder v → v ^ Q = 1) :
    ∀ v : Kˣ, IsOfFinOrder v ↔ v ^ (unitTraceRoots pb B Q).card = 1 := by
  let S := unitTraceRoots pb B Q
  let G : Subgroup Kˣ := (powMonoidHom Q).ker
  have hmem (x : Kˣ) : x ∈ S ↔ x ∈ G :=
    mem_unitTraceRoots pb coeff hθ B hB hdom Q hQ x
  let e : S ≃ G :=
    { toFun := fun x => ⟨x, (hmem x).mp x.property⟩
      invFun := fun x => ⟨x, (hmem x).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype G := Fintype.ofEquiv S e
  have he : Fintype.card G = S.card :=
    (Fintype.card_congr e.symm).trans (Fintype.card_coe S)
  intro v
  constructor
  · intro hv
    let w : G := ⟨v,hcomplete v hv⟩
    have hg := pow_card_eq_one (x := w)
    rw [he] at hg
    exact congrArg Subtype.val hg
  · intro hv
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨S.card,?_,hv⟩
    exact Finset.card_pos.mpr ⟨1,(hmem 1).mpr (one_pow Q)⟩
/-- Supplied table, finite root choices, and a separate zero-row test. -/
def checkedCosetLabels (T : Finset Kˣ) (d : I → ℕ) (b : I ⊕ Z → Kˣ) :
    Finset (I → T) :=
  Finset.univ.filter (fun v =>
    (∀ z : Z, b (.inr z) = 1) ∧ ∀ i : I, (v i : Kˣ)^d i = b (.inl i))

/-- Exact decomposition of every K-point of a binomial system into
    the parametrizations selected by the diagonal root enumeration. -/
theorem checkedCosetLabels_exact (A : Matrix (I ⊕ Z) (I ⊕ D) ℤ)
    (b : I ⊕ Z → Kˣ) (U Ui : Matrix (I ⊕ Z) (I ⊕ Z) ℤ)
    (V Vi : Matrix (I ⊕ D) (I ⊕ D) ℤ) (d : I → ℕ)
    (hcert : checkDiagonalCert A (rectangularDiagonal d) U Ui V Vi = true)
    (T : Finset Kˣ) (q : ℕ) (hb : ∀ i, (unitLaurent U b (.inl i))^q = 1)
    (hT : ∀ z : Kˣ, z ^ (q * ∏ i : I, d i) = 1 → z ∈ T)
    (x : I ⊕ D → Kˣ) :
    unitLaurent A x = b ↔
      ∃ v ∈ checkedCosetLabels T d (unitLaurent U b),
        ∃ y : D → Kˣ, decodedCoset V (fun i => (v i : Kˣ)) y = x := by
  have hh : Ui*U = 1 ∧ V*Vi = 1 ∧ (U*A)*V = rectangularDiagonal d :=
    of_decide_eq_true hcert
  have trans (w : I ⊕ D → Kˣ) :
      unitLaurent A w = b ↔
        unitLaurent (rectangularDiagonal d) (unitLaurent Vi w) = unitLaurent U b := by
    rw [← hh.2.2]
    exact unitLaurent_equation_transport A U Ui V Vi hh.1 hh.2.1 b w
  constructor
  · intro hx
    let w := unitLaurent Vi x
    obtain ⟨h0,hd⟩ := (unitLaurent_rectDiag_eq_iff d _ w).mp ((trans x).mp hx)
    have hv (i : I) : w (.inl i) ∈ T := by
      apply hT
      obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
      rw [hm, ← Nat.mul_assoc, Nat.mul_comm q (d i), pow_mul, pow_mul, hd, hb, one_pow]
    let v : I → T := fun i => ⟨w (.inl i),hv i⟩
    refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0,hd⟩,fun j => w (.inr j),?_⟩
    have he : Sum.elim (fun i => (v i : Kˣ)) (fun j => w (.inr j)) = w := by
      funext j
      cases j <;> rfl
    rw [decodedCoset, he]
    exact (unitLaurent_mul V Vi x).symm.trans (by rw [hh.2.1,unitLaurent_one])
  · rintro ⟨v,hv,y,rfl⟩
    have hV : Vi * V = 1 := mul_eq_one_comm.mp hh.2.1
    apply (trans _).mpr
    rw [decodedCoset, ← unitLaurent_mul Vi V, hV, unitLaurent_one]
    exact (unitLaurent_rectDiag_eq_iff d _ _).mpr (Finset.mem_filter.mp hv).2

end FiniteRoots

#print axioms unitLaurent_equation_transport
#print axioms decodedCoset_as_param
#print axioms mem_unitTraceRoots
#print axioms unitTraceRoots_card_annihilates
#print axioms traceCandidatesByInverse_eq
#print axioms checkedCosetLabels_exact
end Nightfall.FiniteClassification
