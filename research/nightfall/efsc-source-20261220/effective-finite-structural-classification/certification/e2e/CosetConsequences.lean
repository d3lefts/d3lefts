import AffineCosets

open scoped BigOperators
open NumberField Module
open Nightfall.FiniteClassification
namespace Nightfall.Flagship

variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

private theorem point_nsmul_apply (n : ℕ) (f : TorusCharacterPoint D K) (v : D → ℤ) :
    (n • f) v = n • f v := rfl

theorem torusPoint_pow (x : D → Kˣ) (n : ℕ) :
    torusPoint (fun i => x i ^ n) = n • torusPoint x := by
  apply (Pi.basisFun ℤ D).ext
  intro i
  change (Pi.basisFun ℤ D).constr ℤ (fun j => Additive.ofMul (x j ^ n))
      ((Pi.basisFun ℤ D) i) =
    n • (Pi.basisFun ℤ D).constr ℤ (fun j => Additive.ofMul (x j)) ((Pi.basisFun ℤ D) i)
  rw [Basis.constr_basis, Basis.constr_basis]
  rfl

theorem nsmul_mod_torsion (a : Additive Kˣ) (q n : ℕ) (ha : q • a = 0) :
    n • a = (n % q) • a := by
  calc
    n • a = (n % q + q * (n / q)) • a := by rw [Nat.mod_add_div]
    _ = (n % q) • a := by
      rw [add_nsmul]
      have hzero : (q * (n / q)) • a = 0 := by
        rw [mul_nsmul, ha, nsmul_zero]
      rw [hzero, add_zero]

theorem splitCoset_power_feasible (C : SplitCoset D K) (n : ℕ) (hn : 0 < n)
    (hC : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0) :
    (∃ p : TorusCharacterPoint D K, C.Holds (n • p)) ↔
      ∃ p : TorusCharacterPoint D K, C.Holds (n • p) ∧
        ∀ v, NumberField.Units.torsionOrder K • p v = 0 := by
  classical
  constructor
  · rintro ⟨p,hp⟩
    let z : D → Additive Kˣ := fun i => if i ∈ C.fixed then p (C.basis i) else 0
    let p' : TorusCharacterPoint D K := C.basis.constr ℤ z
    have hz (i : D) : NumberField.Units.torsionOrder K • z i = 0 := by
      by_cases hi : i ∈ C.fixed
      · have hh : NumberField.Units.torsionOrder K • (n • p (C.basis i)) = 0 := by
          rw [← point_nsmul_apply,hp i hi,hC]
        have hmul : ((NumberField.Units.torsionOrder K * n : ℕ) : ℤ) • p (C.basis i) = 0 := by
          rw [natCast_zsmul, Nat.mul_comm, mul_nsmul]
          exact hh
        have hm : ((NumberField.Units.torsionOrder K * n : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast (Nat.mul_ne_zero (NumberField.Units.torsionOrder_pos K).ne' hn.ne')
        simpa [z,hi] using numberField_torsion_saturation _ _ hm hmul
      · simp [z,hi]
    refine ⟨p',?_,?_⟩
    · intro i hi
      rw [point_nsmul_apply,Basis.constr_basis]
      simpa [z,hi,point_nsmul_apply] using hp i hi
    · intro v
      have hle : ⊤ ≤ (torsionSubmodule (K := K) (NumberField.Units.torsionOrder K)).comap p' := by
        rw [← C.basis.span_eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change NumberField.Units.torsionOrder K • p' (C.basis i) = 0
        rw [Basis.constr_basis]
        exact hz i
      exact hle (Submodule.mem_top)
  · rintro ⟨p,hp,_⟩
    exact ⟨p,hp⟩

/-- Fixed-support version of the finite-alphabet consequence. -/
theorem splitCoset_finite_alphabet (C : SplitCoset D K) (n : ℕ) (hn : 0 < n)
    (hC : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0) :
    (∃ x : D → Kˣ, C.Holds (torusPoint (fun i => x i ^ n))) ↔
      ∃ x : D → Kˣ, C.Holds (torusPoint (fun i => x i ^ n)) ∧
        ∀ i, (x i : K) ^ NumberField.Units.torsionOrder K = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [torusPoint_pow] at hx
    obtain ⟨p,hp,ht⟩ := (splitCoset_power_feasible C n hn hC).mp ⟨torusPoint x,hx⟩
    obtain ⟨y,rfl⟩ := torusPoint_surjective p
    refine ⟨y,?_,?_⟩
    · rw [torusPoint_pow]
      exact hp
    · intro i
      have hh := ht ((Pi.basisFun ℤ D) i)
      rw [torusPoint,Basis.constr_basis] at hh
      exact congrArg (fun a : Additive Kˣ => (a.toMul : K)) hh
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩

/-- Exact unpowered preimages of a torsion coset are periodic in the
    exponent. There is no assertion of equality of powered point sets. -/
theorem splitCoset_unpowered_periodic (C : SplitCoset D K)
    (x : D → Kˣ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hC : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0)
    (hmod : n % NumberField.Units.torsionOrder K = m % NumberField.Units.torsionOrder K) :
    C.Holds (torusPoint (fun i => x i ^ n)) ↔
      C.Holds (torusPoint (fun i => x i ^ m)) := by
  rw [torusPoint_pow,torusPoint_pow]
  let q := NumberField.Units.torsionOrder K
  let p := torusPoint x
  have transfer (a b : ℕ) (ha : 0 < a) (hab : a % q = b % q)
      (h : C.Holds (a • p)) : C.Holds (b • p) := by
    intro i hi
    have hna : q • (a • p (C.basis i)) = 0 := by
      rw [← point_nsmul_apply,h i hi]
      exact hC i
    have hmul : ((q * a : ℕ) : ℤ) • p (C.basis i) = 0 := by
      rw [natCast_zsmul, Nat.mul_comm, mul_nsmul]
      exact hna
    have hz : ((q * a : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.mul_ne_zero (NumberField.Units.torsionOrder_pos K).ne' ha.ne')
    have ht := numberField_torsion_saturation _ _ hz hmul
    rw [point_nsmul_apply,nsmul_mod_torsion _ q _ ht,← hab,
        ← nsmul_mod_torsion _ q _ ht,← point_nsmul_apply]
    exact h i hi
  exact ⟨transfer n m hn hmod,transfer m n hm hmod.symm⟩



/-- The original high-power polynomial system on a given support has
    a witness exactly when one exists on the finite torsion alphabet. -/
theorem affine_polynomial_finite_alphabet
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val)
    (S : Finset D) (n : ℕ) (hn : polynomialThreshold pb.dim c P r ≤ n) :
    (∃ u : S → Kˣ, ∀ j, MvPolynomial.eval (fun d => assembleSupport S u d ^ n) (P j) = 0) ↔
      ∃ u : S → Kˣ, (∀ i, (u i : K) ^ NumberField.Units.torsionOrder K = 1) ∧
        ∀ j, MvPolynomial.eval (fun d => assembleSupport S u d ^ n) (P j) = 0 := by
  obtain ⟨C,hphase,hC⟩ := affine_polynomial_split_coset_capture pb c hc P r hr
  have hp : 0 < n := by
    apply lt_of_lt_of_le _ hn
    unfold polynomialThreshold
    exact effectiveThreshold_pos _ _ _ _
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨k,hk,hm⟩ := (hC S u n hn).mp hu
    obtain ⟨w,hw,ht⟩ := (splitCoset_finite_alphabet k n hp (hphase S k hk)).mp ⟨u,hm⟩
    exact ⟨w,ht,(hC S w n hn).mpr ⟨k,hk,hw⟩⟩
  · rintro ⟨u,_,hu⟩
    exact ⟨u,hu⟩

theorem affine_polynomial_unpowered_periodic
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val)
    (S : Finset D) (u : S → Kˣ) (n m : ℕ)
    (hn : polynomialThreshold pb.dim c P r ≤ n) (hm : polynomialThreshold pb.dim c P r ≤ m)
    (hmod : n % NumberField.Units.torsionOrder K = m % NumberField.Units.torsionOrder K) :
    (∀ j, MvPolynomial.eval (fun d => assembleSupport S u d ^ n) (P j) = 0) ↔
      (∀ j, MvPolynomial.eval (fun d => assembleSupport S u d ^ m) (P j) = 0) := by
  obtain ⟨C,hphase,hC⟩ := affine_polynomial_split_coset_capture pb c hc P r hr
  have hN : 0 < polynomialThreshold pb.dim c P r := by
    unfold polynomialThreshold
    exact effectiveThreshold_pos _ _ _ _
  rw [hC S u n hn,hC S u m hm]
  constructor
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,(splitCoset_unpowered_periodic k u n m (hN.trans_le hn) (hN.trans_le hm) (hphase S k hk) hmod).mp hp⟩
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,(splitCoset_unpowered_periodic k u n m (hN.trans_le hn) (hN.trans_le hm) (hphase S k hk) hmod).mpr hp⟩

/-- Every affine input has a canonical support and unit coordinates. -/
def coordinateSupport (x : D → K) : Finset D :=
  Finset.univ.filter (fun i => x i ≠ 0)

def supportedUnits (x : D → K) : coordinateSupport x → Kˣ :=
  fun i => Units.mk0 (x i.val) (Finset.mem_filter.mp i.property).2

theorem assemble_supportedUnits (x : D → K) :
    assembleSupport (coordinateSupport x) (supportedUnits x) = x := by
  funext i
  by_cases h : x i = 0
  · simp [assembleSupport,coordinateSupport,h]
  · simp [assembleSupport,coordinateSupport,h,supportedUnits]

/-- Unqualified affine-point endpoint: no support hypothesis on x. -/
theorem affine_polynomial_all_inputs
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val) :
    ∃ C : (S : Finset D) → Finset (SplitCoset S K),
      (∀ S k, k ∈ C S → ∀ i, NumberField.Units.torsionOrder K • k.phase i = 0) ∧
      ∀ (x : D → K) n, polynomialThreshold pb.dim c P r ≤ n →
        ((∀ j, MvPolynomial.eval (fun d => x d ^ n) (P j) = 0) ↔
        ∃ k ∈ C (coordinateSupport x), k.Holds (torusPoint (fun i => supportedUnits x i ^ n))) := by
  obtain ⟨C,hphase,hC⟩ := affine_polynomial_split_coset_capture pb c hc P r hr
  refine ⟨C,hphase,?_⟩
  intro x n hn
  have h := hC (coordinateSupport x) (supportedUnits x) n hn
  rw [assemble_supportedUnits] at h
  exact h

#print axioms affine_polynomial_all_inputs
#print axioms splitCoset_power_feasible
#print axioms affine_polynomial_finite_alphabet
#print axioms affine_polynomial_unpowered_periodic
end Nightfall.Flagship
