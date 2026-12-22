import Nightfall.TemplateCore
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators
namespace Nightfall.Recoverability

variable {K D J A : Type*} [Field K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

/-- The finite slot list belongs to the symbolic coefficient ring, never
    to a specialization. -/
noncomputable def collisionPolynomial (P : J → MvPolynomial D (MvPolynomial A K))
    (j : J) : MvPolynomial (D ⊕ D) (MvPolynomial A K) :=
  MvPolynomial.rename Sum.inl (P j) - MvPolynomial.rename Sum.inr (P j)

noncomputable def collisionSlots (P : J → MvPolynomial D (MvPolynomial A K)) :
    Finset ((D ⊕ D) →₀ ℕ) :=
  Finset.univ.biUnion (fun j => (collisionPolynomial P j).support)

noncomputable def specialize (P : J → MvPolynomial D (MvPolynomial A K))
    (z : A → K) (j : J) : MvPolynomial D K :=
  MvPolynomial.map (MvPolynomial.eval z) (P j)

theorem specialization_rows (P : J → MvPolynomial D (MvPolynomial A K))
    (z : A → K) (x y : D → K) :
    ((fun j => MvPolynomial.eval x (specialize P z j)) =
      (fun j => MvPolynomial.eval y (specialize P z j))) ↔
    ∀ j, ∑ i : collisionSlots P,
      MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val) *
        monomialRows (fun (i : collisionSlots P) d => i.val d)
          (Sum.elim x y) i = 0 := by
  classical
  have hp (j : J) :
      MvPolynomial.eval x (specialize P z j) - MvPolynomial.eval y (specialize P z j) =
      ∑ i : collisionSlots P,
        MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val) *
          monomialRows (fun (i : collisionSlots P) d => i.val d)
            (Sum.elim x y) i := by
    have hcollision :
        MvPolynomial.rename Sum.inl (specialize P z j) -
          MvPolynomial.rename Sum.inr (specialize P z j) =
        MvPolynomial.map (MvPolynomial.eval z) (collisionPolynomial P j) := by
      simp [specialize, collisionPolynomial, MvPolynomial.map_rename]
    have heval :
        MvPolynomial.eval x (specialize P z j) - MvPolynomial.eval y (specialize P z j) =
        MvPolynomial.eval (Sum.elim x y)
          (MvPolynomial.map (MvPolynomial.eval z) (collisionPolynomial P j)) := by
      rw [← hcollision]
      simp [MvPolynomial.eval_rename, Function.comp_def]
    rw [heval]
    let f : ((D ⊕ D) →₀ ℕ) → K := fun i =>
      MvPolynomial.eval z ((collisionPolynomial P j).coeff i) *
        ∏ d : D ⊕ D, (Sum.elim x y) d ^ i d
    have hf (i : (D ⊕ D) →₀ ℕ) :
        i.prod (fun d n => (Sum.elim x y) d ^ n) =
          ∏ d : D ⊕ D, (Sum.elim x y) d ^ i d := by
      unfold Finsupp.prod
      apply Finset.prod_subset (Finset.subset_univ _)
      intro d _ hd
      simp [Finsupp.notMem_support_iff.mp hd]
    have he : MvPolynomial.eval (Sum.elim x y)
        (MvPolynomial.map (MvPolynomial.eval z) (collisionPolynomial P j)) =
        ∑ i ∈ (collisionPolynomial P j).support, f i := by
      rw [MvPolynomial.eval_map]
      conv_lhs => rw [(collisionPolynomial P j).as_sum]
      simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
      apply Finset.sum_congr rfl
      intro i _
      rw [hf]
    rw [he]
    have hs : (collisionPolynomial P j).support ⊆ collisionSlots P := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
    calc
      _ = ∑ i ∈ collisionSlots P, f i := by
        apply Finset.sum_subset hs
        intro i _ hi
        simp only [f, MvPolynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
      _ = ∑ i : collisionSlots P, f i := (Finset.sum_coe_sort _ f).symm
      _ = _ := rfl
  rw [funext_iff]
  simp only [← hp, sub_eq_zero]

/-- A certificate-finite template index, obtained by filtering the finite
    label space by semantic admissibility. Classical filtering here is
    not an executable rational-point decision method. -/
noncomputable def admissibleTemplates (P : J → MvPolynomial D (MvPolynomial A K))
    (T : Finset K) : Finset (PhaseTemplate (collisionSlots P) T) := by
  classical
  exact Finset.univ.filter fun L =>
    labelAdmissible (fun (i : collisionSlots P) d => i.val d) T L

theorem mem_admissibleTemplates (P : J → MvPolynomial D (MvPolynomial A K))
    (T : Finset K) (L : PhaseTemplate (collisionSlots P) T) :
    L ∈ admissibleTemplates P T ↔
      labelAdmissible (fun (i : collisionSlots P) d => i.val d) T L := by
  classical
  simp [admissibleTemplates]

/-- This is the polynomial-parameter zero predicate of the fixed template.
    It has one group for each admissible label. -/
def parameterBad (P : J → MvPolynomial D (MvPolynomial A K)) (T : Finset K)
    (z : A → K) : Prop :=
  ∃ L ∈ admissibleTemplates P T, ∀ j k,
    MvPolynomial.eval z (labelEquation (fun j (i : collisionSlots P) =>
      (collisionPolynomial P j).coeff i.val) T L j k) = 0

theorem parameterBad_iff (P : J → MvPolynomial D (MvPolynomial A K)) (T : Finset K)
    (z : A → K) :
    parameterBad P T z ↔ ∃ L : PhaseTemplate (collisionSlots P) T,
      labelAdmissible (fun (i : collisionSlots P) d => i.val d) T L ∧
      labelZero (fun j (i : collisionSlots P) =>
        MvPolynomial.eval z ((collisionPolynomial P j).coeff i.val)) T L := by
  unfold parameterBad
  apply exists_congr
  intro L
  exact and_congr (mem_admissibleTemplates P T L) (labelEquation_eval _ T L z)

end Nightfall.Recoverability
