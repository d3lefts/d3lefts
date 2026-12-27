import SplitCosetClosure
import ExecutableCatalogue

open scoped BigOperators
open Nightfall.PoweredClosure
namespace Nightfall.Flagship
variable {K D I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]

/-- The fixed-support finite-label locus is affine polynomial closed.
    No Laurent denominator clearing is needed: the original monomials
    themselves occur on both sides of the phase equations. -/
def fieldBinomialSet (T : Finset K) (a : J → I → K) (α : I → D → ℕ) : Set (D → K) :=
  {x | binomialLocus T a (fun i => ∏ d : D, x d ^ α i d)}

noncomputable def plainMonomial (e : D → ℕ) : MvPolynomial D K :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1

theorem eval_plainMonomial (e : D → ℕ) (x : D → K) :
    MvPolynomial.eval x (plainMonomial e) = ∏ d : D, x d ^ e d := by
  simp only [plainMonomial, MvPolynomial.eval_monomial, one_mul]
  unfold Finsupp.prod
  have hr (d : D) : Finsupp.equivFunOnFinite.symm e d = e d := congrFun
    (Finsupp.equivFunOnFinite.apply_symm_apply e) d
  simp_rw [hr]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro d _ hd
  have h0 := Finsupp.notMem_support_iff.mp hd
  simp [← hr, h0]

noncomputable def labelPolynomial (α : I → D → ℕ) (r : I → I) (b : I → K) (i : I) :
    MvPolynomial D K :=
  plainMonomial (α i) - plainMonomial (α (r i)) * MvPolynomial.C (b i)

theorem eval_labelPolynomial (α : I → D → ℕ) (r : I → I) (b : I → K)
    (i : I) (x : D → K) :
    MvPolynomial.eval x (labelPolynomial α r b i) = 0 ↔
      (∏ d : D, x d ^ α i d) = (∏ d : D, x d ^ α (r i) d) * b i := by
  simp [labelPolynomial, eval_plainMonomial, sub_eq_zero]

theorem fieldBinomialSet_closed (T : Finset K) (a : J → I → K) (α : I → D → ℕ) :
    affineClosure (fieldBinomialSet T a α) ⊆ fieldBinomialSet T a α := by
  classical
  let labels := retainedLabels T a
  let Z (l : labels) : Set (D → K) := {x | ∀ i,
    MvPolynomial.eval x (labelPolynomial α l.val.1 (fun i => (l.val.2 i : K)) i) = 0}
  have hset : fieldBinomialSet T a α = {x | ∃ l : labels, x ∈ Z l} := by
    ext x
    constructor
    · rintro ⟨l,hl,h⟩
      exact ⟨⟨l,hl⟩,fun i => (eval_labelPolynomial _ _ _ _ _).mpr (h i)⟩
    · rintro ⟨l,h⟩
      exact ⟨l.val,l.property,fun i => (eval_labelPolynomial _ _ _ _ _).mp (h i)⟩
  rw [hset, affineClosure_finite_family Z]
  rintro x ⟨l,h⟩
  exact ⟨l,fun i => h _ (fun y hy => hy i)⟩

/-- A chart whose powered free points all satisfy the retained-label
    equations lies wholly in the same locus. -/
theorem chart_subset_of_power_grid (T : Finset K) (a : J → I → K) (α : I → D → ℕ)
    (C : SplitCoset D K) (n : ℕ) (hn : 0 < n)
    (h : ∀ u : D → Kˣ, param C.paramPhase C.paramExponent (fun i => u i ^ n) ∈
      fieldBinomialSet T a α) :
    Set.range (param C.paramPhase C.paramExponent) ⊆ fieldBinomialSet T a α := by
  rintro _ ⟨u,rfl⟩
  apply fieldBinomialSet_closed
  have hp : param C.paramPhase C.paramExponent u ∈ affineClosure
      (Set.range (param C.paramPhase C.paramExponent)) := fun P hP => hP _ ⟨u,rfl⟩
  rw [← powered_param_affineClosure C.paramPhase C.paramExponent n hn.ne'] at hp
  exact fun P hP => hp P (by rintro _ ⟨v,rfl⟩; exact hP _ (h v))

#print axioms chart_subset_of_power_grid
end Nightfall.Flagship

namespace Nightfall.Flagship
open Nightfall.PoweredClosure
variable {K D I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]

/-- From uniform high-power capture to coverage of *every* rational split
    torsion coset in the original solution set.  The single exponent
    N*q+1 makes fixed phases unchanged, and free powers form a dense grid. -/
theorem rational_split_chart_subset
    (T : Finset K) (a : J → I → K) (α : I → D → ℕ)
    (V : Set (D → K)) (N : ℕ) (C : SplitCoset D K)
    (hC : ∀ i, NumberField.Units.torsionOrder K • C.phase i = 0)
    (hV : Set.range (param C.paramPhase C.paramExponent) ⊆ V)
    (hcap : ∀ n, N ≤ n → ∀ x : D → Kˣ,
      (fun i => ((x i ^ n : Kˣ) : K)) ∈ V →
      (fun i => ((x i ^ n : Kˣ) : K)) ∈ fieldBinomialSet T a α) :
    Set.range (param C.paramPhase C.paramExponent) ⊆ fieldBinomialSet T a α := by
  let q := NumberField.Units.torsionOrder K
  let n := N*q+1
  have hn : 0 < n := Nat.succ_pos _
  have hN : N ≤ n := by
    calc
      N = N*1 := by simp
      _ ≤ N*q := Nat.mul_le_mul_left N (NumberField.Units.torsionOrder_pos K)
      _ ≤ n := Nat.le_succ _
  let v (i : D) := (C.phase i).toMul
  have hv (i : D) : v i ^ q = 1 := by
    have h := congrArg (fun z : Additive Kˣ => z.toMul) (hC i)
    exact h
  have hpow : (fun i => v i ^ n) = v := by
    funext i
    dsimp [n]
    rw [pow_succ, Nat.mul_comm N q, pow_mul, hv i, one_pow, one_mul]
  apply chart_subset_of_power_grid T a α C n hn
  intro u
  let x := C.decode v u
  have hparam : (fun i => ((x i ^ n : Kˣ) : K)) =
      param C.paramPhase C.paramExponent (fun i => u i ^ n) := by
    have he := C.decode_pow v u n
    rw [hpow] at he
    exact (congrArg (fun z : D → Kˣ => fun i => (z i : K)) he).symm.trans (C.decode_param _)
  rw [← hparam]
  exact hcap n hN x (hV ⟨(fun i => u i ^ n), hparam.symm⟩)

#print axioms rational_split_chart_subset
end Nightfall.Flagship
