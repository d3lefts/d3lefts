import PolynomialInput

open scoped BigOperators
open NumberField Module
open Nightfall.FiniteClassification
namespace Nightfall.Flagship

variable {K D I J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]

def rootUnit (T : Finset K)
    (hT : ∀ z, z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1)
    (z : T) : Kˣ :=
  Units.mk0 z.val (by
    intro hz
    have h := (hT z.val).mp z.property
    rw [hz,zero_pow (NumberField.Units.torsionOrder_pos K).ne'] at h
    exact zero_ne_one h)

noncomputable def unitRootTable (T : Finset K)
    (hT : ∀ z, z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1) :
    Finset (Additive Kˣ) := by
  classical
  exact T.attach.image (fun z => Additive.ofMul (rootUnit T hT z))

theorem mem_unitRootTable (T : Finset K)
    (hT : ∀ z, z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1)
    (a : Additive Kˣ) :
    a ∈ unitRootTable T hT ↔ NumberField.Units.torsionOrder K • a = 0 := by
  classical
  have he (z : T) : NumberField.Units.torsionOrder K •
      Additive.ofMul (rootUnit T hT z) = 0 := by
    apply Additive.toMul.injective
    apply Units.ext
    change z.val ^ NumberField.Units.torsionOrder K = 1
    exact (hT _).mp z.property
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact he z
  · intro h
    have hp : (a.toMul : K) ^ NumberField.Units.torsionOrder K = 1 := by
      have hh := congrArg (fun b : Additive Kˣ => (b.toMul : K)) h
      exact hh
    let z : T := ⟨a.toMul, (hT _).mpr hp⟩
    apply Finset.mem_image.mpr
    refine ⟨z,Finset.mem_attach _ _,?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    rfl

/-- A finite union of split cosets is exactly the finite binomial locus
    on a fixed torus. Both directions, including merged blocks, are retained. -/
theorem fixed_support_binomial_cosets
    (T : Finset K) (hT : ∀ z, z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1)
    (a : J → I → K) (α : I → D → ℕ) :
    ∃ C : Finset (SplitCoset D K),
      (∀ c ∈ C, ∀ i, NumberField.Units.torsionOrder K • c.phase i = 0) ∧
      (∀ x : D → Kˣ,
        binomialLocus T a (fun i => (supportUnitMonomial α x i : K)) ↔
          ∃ c ∈ C, c.Holds (torusPoint x)) := by
  classical
  let Ls := retainedLabels T a
  let A (L : Ls) := monomialDifferenceMatrix α id L.val.1
  let b (L : Ls) (i : I) := Additive.ofMul (rootUnit T hT (L.val.2 i))
  have hb (L : Ls) (i : I) : NumberField.Units.torsionOrder K • b L i = 0 := by
    apply (mem_unitRootTable T hT _).mp
    exact Finset.mem_image.mpr ⟨_,Finset.mem_attach _ _,rfl⟩
  have hex (L : Ls) := binomial_split_coset_classification
    (A L) (b L) (hb L) (unitRootTable T hT) (mem_unitRootTable T hT)
  choose C hC using hex
  let U := Ls.attach.biUnion C
  refine ⟨U,?_,?_⟩
  · intro c hc i
    obtain ⟨L,_,hL⟩ := Finset.mem_biUnion.mp hc
    exact (hC L).1 c hL i
  · intro x
    have he (L : Ls) (i : I) :
        torusPoint x (A L i) = b L i ↔
        (supportUnitMonomial α x i : K) =
          (supportUnitMonomial α x (L.val.1 i) : K) * (L.val.2 i : K) := by
      have hchar : (torusPoint x (A L i)).toMul =
          supportUnitMonomial α x i / supportUnitMonomial α x (L.val.1 i) := by
        rw [torusPoint_apply]
        change (intMatrixAct (A L) (fun d => Additive.ofMul (x d)) i).toMul = _
        rw [intMatrixAct_toMul,unitLaurent_monomialDifference]
        rfl
      constructor
      · intro h
        have hh := congrArg (fun a : Additive Kˣ => (a.toMul : K)) h
        rw [hchar, Units.val_div_eq_div_val] at hh
        change _ / _ = (L.val.2 i : K) at hh
        exact (div_eq_iff (Units.ne_zero _)).mp hh |>.trans (mul_comm _ _)
      · intro h
        apply Additive.toMul.injective
        apply Units.ext
        rw [hchar,Units.val_div_eq_div_val]
        change _ / _ = (L.val.2 i : K)
        apply (div_eq_iff (Units.ne_zero _)).mpr
        exact h.trans (mul_comm _ _)
    constructor
    · rintro ⟨L,hL,hv⟩
      let l : Ls := ⟨L,hL⟩
      obtain ⟨c,hc,hm⟩ := ((hC l).2 (torusPoint x)).mp (fun i => (he l i).mpr (hv i))
      exact ⟨c,Finset.mem_biUnion.mpr ⟨l,Finset.mem_attach _ _,hc⟩,hm⟩
    · rintro ⟨c,hc,hm⟩
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hc
      have hr := ((hC l).2 (torusPoint x)).mpr ⟨c,hl,hm⟩
      exact ⟨l.val,l.property,fun i => (he l i).mp (hr i)⟩

def survivingTerms (α : I → D → ℕ) (S : Finset D) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∀ d, d ∉ S → α i d = 0)

theorem affine_active_support (α : I → D → ℕ) (S : Finset D) (u : S → Kˣ) :
    activeTerms (affineMonomial α (assembleSupport S u)) = survivingTerms α S := by
  classical
  ext i
  rw [activeTerms,survivingTerms,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  unfold affineMonomial
  rw [monomial_on_assembled_support]
  split_ifs with h
  · constructor
    · exact fun _ => h
    · intro _
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (Units.ne_zero _))
  · simp [h]

theorem affine_support_binomial_cosets
    (T : Finset K) (hT : ∀ z, z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1)
    (a : J → I → K) (α : I → D → ℕ) (S : Finset D) :
    ∃ C : Finset (SplitCoset S K),
      (∀ c ∈ C, ∀ i, NumberField.Units.torsionOrder K • c.phase i = 0) ∧
      (∀ u : S → Kˣ, affineBinomialLocus T a (affineMonomial α (assembleSupport S u)) ↔
        ∃ c ∈ C, c.Holds (torusPoint u)) := by
  classical
  let R := survivingTerms α S
  let β : R → S → ℕ := fun i d => α i.val d.val
  obtain ⟨C,hphase,hC⟩ := fixed_support_binomial_cosets T hT
    (fun j (i : R) => a j i) β
  refine ⟨C,hphase,?_⟩
  intro u
  unfold affineBinomialLocus
  rw [affine_active_support α S u]
  have hm (i : R) : affineMonomial α (assembleSupport S u) i =
      (supportUnitMonomial β u i : K) := by
    unfold affineMonomial
    rw [monomial_on_assembled_support, if_pos ((Finset.mem_filter.mp i.property).2)]
    simp [supportUnitMonomial,β]
  rw [show (fun i : R => affineMonomial α (assembleSupport S u) i) =
    (fun i : R => (supportUnitMonomial β u i : K)) from funext hm]
  exact hC u

/-- End-to-end rational-point capture, from arbitrary affine polynomial
    input and its exact number-field presentation. No supplied threshold,
    root list, monomial grouping or integer diagonalization is assumed.
    The finite coset family here is mathematical data (not yet extracted
    executable Smith normal form). -/
theorem affine_polynomial_split_coset_capture
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen^pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0)
    (P : J → MvPolynomial D K)
    (r : J → systemTerms P → Fin pb.dim → ℚ)
    (hr : ∀ j i, systemCoefficient P j i = ∑ d : Fin pb.dim, (r j i d : K) * pb.gen^d.val) :
    ∃ C : (S : Finset D) → Finset (SplitCoset S K),
      (∀ S k, k ∈ C S → ∀ i, NumberField.Units.torsionOrder K • k.phase i = 0) ∧
      (∀ (S : Finset D) (u : S → Kˣ) (n : ℕ), polynomialThreshold pb.dim c P r ≤ n →
        ((∀ j, MvPolynomial.eval (fun d => assembleSupport S u d ^ n) (P j) = 0) ↔
          ∃ k ∈ C S, k.Holds (torusPoint (fun i => u i ^ n)))) := by
  classical
  let T := computedRootTable pb c
  have hT (z : K) : z ∈ T ↔ z ^ NumberField.Units.torsionOrder K = 1 := by
    rw [show T = rootTable K from computedRootTable_eq_rootTable pb c hc]
    exact mem_rootTable z
  have hS (S : Finset D) := affine_support_binomial_cosets T hT
    (systemCoefficient P) (systemExponent P) S
  choose C hC using hS
  refine ⟨C,fun S k hk => (hC S).1 k hk,?_⟩
  intro S u n hn
  have hp : 0 < n := by
    apply lt_of_lt_of_le _ hn
    unfold polynomialThreshold
    exact effectiveThreshold_pos _ _ _ _
  have he : (fun d => assembleSupport S u d ^ n) =
      assembleSupport S (fun i => u i ^ n) := by
    funext d
    by_cases hd : d ∈ S
    · simp [assembleSupport,hd]
    · simp [assembleSupport,hd,zero_pow hp.ne']
  rw [affine_system_computed_roots_capture pb c hc P r hr (assembleSupport S u) n hn,he]
  exact (hC S).2 (fun i => u i ^ n)

#print axioms fixed_support_binomial_cosets
#print axioms affine_support_binomial_cosets
#print axioms affine_polynomial_split_coset_capture
end Nightfall.Flagship
