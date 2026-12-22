import Nightfall.RealEmbedding
import Nightfall.SymbolicRows

open scoped BigOperators
namespace Nightfall.Recoverability

def signedRoots : Finset ℚ := {-1,1}

theorem signedRoots_values (t : ℚ) (ht : t ∈ signedRoots) : t = -1 ∨ t = 1 := by
  simpa [signedRoots] using ht

/-- Relabel every phase by an equivalence of the root alphabets. -/
def relabelTemplate {K I : Type*} [DecidableEq I] {T : Finset ℚ} {U : Finset K}
    (e : T ≃ U) (L : PhaseTemplate I T) : PhaseTemplate I U :=
  ⟨L.1,L.2.1,fun i => e (L.2.2 i)⟩

theorem relabelTemplate_surjective {K I : Type*} [DecidableEq I]
    {T : Finset ℚ} {U : Finset K} (e : T ≃ U) :
    Function.Surjective (relabelTemplate (I := I) e) := by
  rintro ⟨S,r,phase⟩
  refine ⟨⟨S,r,fun i => e.symm (phase i)⟩,?_⟩
  simp [relabelTemplate]

theorem labelAdmissible_relabel {K D I : Type*} [Field K] [CharZero K] [DecidableEq K]
    [Fintype D] [Fintype I] [DecidableEq I]
    (α : I → D ⊕ D → ℕ) (T : Finset ℚ) (U : Finset K)
    (e : T ≃ U) (he : ∀ t : T, (e t : K) = (t.val : K)) (L : PhaseTemplate I T) :
    labelAdmissible α U (relabelTemplate e L) ↔ interpretedLabel (Rat.castHom K) α T L := by
  simp only [labelAdmissible,interpretedLabel,relabelTemplate,he]
  rfl

/-- The coefficient equations use the same grouping and the transported
    rational phase values; no height bounds or input points enter here. -/
def rationalLabelZero {K I J : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] (a : J → I → K) (T : Finset ℚ) (L : PhaseTemplate I T) : Prop :=
  ∀ j : J, ∀ k : L.1,
    (∑ i ∈ Finset.univ.filter (fun i : L.1 => L.2.1 i = k),
      a j i * ((L.2.2 i).val : K)) = 0

theorem labelZero_relabel {K I J : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype J]
    (a : J → I → K) (T : Finset ℚ) (U : Finset K)
    (e : T ≃ U) (he : ∀ t : T, (e t : K) = (t.val : K)) (L : PhaseTemplate I T) :
    labelZero a U (relabelTemplate e L) ↔ rationalLabelZero a T L := by
  simp only [labelZero,rationalLabelZero,relabelTemplate,he]
  rfl

/-- All admissibility decisions in the parameter catalogue may be made
    once over the rationals, while coefficient evaluations stay in K. -/
theorem parameterBad_rational_catalogue {K D J A : Type*}
    [Field K] [CharZero K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype J]
    (emb : K →+* ℝ)
    (P : J → MvPolynomial D (MvPolynomial A K)) (U : Finset K)
    (e : signedRoots ≃ U) (he : ∀ t : signedRoots, (e t : K) = (t.val : K)) (z : A → K) :
    parameterBad P U z ↔ ∃ L : PhaseTemplate (collisionSlots P) signedRoots,
      labelAdmissible (fun (i : collisionSlots P) d => i.val d) signedRoots L ∧
      rationalLabelZero (fun j (i : collisionSlots P) =>
        MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val)) signedRoots L := by
  classical
  rw [parameterBad_iff]
  let α : collisionSlots P → D ⊕ D → ℕ := fun i d => i.val d
  let a : J → collisionSlots P → K :=
    fun j i => MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val)
  have hL (L : PhaseTemplate (collisionSlots P) signedRoots) :
      labelAdmissible α U (relabelTemplate e L) ↔ labelAdmissible α signedRoots L :=
    (labelAdmissible_relabel α signedRoots U e he L).trans
      (embedded_label_rational_iff emb α signedRoots L signedRoots_values)
  have hz (L : PhaseTemplate (collisionSlots P) signedRoots) :
      labelZero a U (relabelTemplate e L) ↔ rationalLabelZero a signedRoots L :=
    labelZero_relabel a signedRoots U e he L
  constructor
  · rintro ⟨L,hL',hz'⟩
    obtain ⟨R,rfl⟩ := relabelTemplate_surjective e L
    exact ⟨R,(hL R).mp hL',(hz R).mp hz'⟩
  · rintro ⟨R,hR,hRz⟩
    exact ⟨relabelTemplate e R,(hL R).mpr hR,(hz R).mpr hRz⟩

/-- Every positive-order root of unity in a real-embedded field is a
    sign, by the order structure of the real numbers. -/
theorem real_embedded_root_sign {K : Type*} [Field K] [CharZero K]
    (e : K →+* ℝ) (q : ℕ) (hq : 0 < q) (x : K) (hx : x^q=1) :
    x = -1 ∨ x = 1 := by
  have hx' : (e x)^q=1 := by rw [← map_pow,hx,map_one]
  have ha : |e x|=1 := (abs_pow_eq_one _ hq.ne').mp (by simp [hx'])
  have h : e x = -1 ∨ e x = 1 := by
    by_cases hn : 0 ≤ e x
    · exact Or.inr (by simpa [abs_of_nonneg hn] using ha)
    · exact Or.inl (by rw [abs_of_nonpos (le_of_not_ge hn)] at ha; linarith)
  rcases h with h|h
  · exact Or.inl (e.injective (by simpa using h))
  · exact Or.inr (e.injective (by simpa using h))

/-- A root alphabet containing both signs and no nonreal roots is
    equivalent to the rational sign alphabet, with compatible values. -/
noncomputable def signedRootEquiv {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (emb : K →+* ℝ) (q : ℕ) (hq : 0 < q) (hneg : (-1 : K)^q=1)
    (U : Finset K) (hU : ∀ x, x ∈ U ↔ x^q=1) : signedRoots ≃ U :=
  Equiv.ofBijective (fun t : signedRoots => ⟨(t.val : K),by
    apply (hU _).mpr
    rcases signedRoots_values t.val t.property with ht|ht
    · simpa [ht] using hneg
    · simp [ht]⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact Rat.cast_injective (congrArg Subtype.val h)
    · intro x
      rcases real_embedded_root_sign emb q hq x.val ((hU _).mp x.property) with h|h
      · refine ⟨⟨-1,by simp [signedRoots]⟩,?_⟩
        apply Subtype.ext
        simpa using h.symm
      · refine ⟨⟨1,by simp [signedRoots]⟩,?_⟩
        apply Subtype.ext
        simpa using h.symm)

theorem signedRootEquiv_value {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (emb : K →+* ℝ) (q : ℕ) (hq : 0 < q) (hneg : (-1 : K)^q=1)
    (U : Finset K) (hU : ∀ x, x ∈ U ↔ x^q=1) (t : signedRoots) :
    (signedRootEquiv emb q hq hneg U hU t : K) = (t.val : K) := rfl

end Nightfall.Recoverability
