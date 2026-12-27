import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace Nightfall.PoweredClosure
open LaurentPolynomial

variable {K : Type*} [Field K]

def powerGrid (n : ℕ) : Set Kˣ := Set.range (fun u : Kˣ => u ^ n)

theorem powerGrid_infinite [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    (powerGrid (K := K) n).Infinite := by
  let v (k : ℕ) : Kˣ := Units.mk0 ((k + 1 : ℕ) : K) (by exact_mod_cast Nat.succ_ne_zero k)
  apply (Set.infinite_range_of_injective (f := fun k : ℕ => v k ^ n) ?_).mono
  · rintro _ ⟨k, rfl⟩
    exact ⟨v k, rfl⟩
  · intro a b h
    have hval := congrArg (fun u : Kˣ => (u : K)) h
    have hcast : (((a+1)^n : ℕ) : K) = (((b+1)^n : ℕ) : K) := by
      simpa [v, Nat.cast_pow] using hval
    have he := Nat.pow_left_injective hn (Nat.cast_injective hcast)
    omega

theorem laurent_eval_eq_zero_of_infinite (S : Set Kˣ) (hS : S.Infinite)
    (f : LaurentPolynomial K)
    (h : ∀ u ∈ S, LaurentPolynomial.eval₂ (RingHom.id K) u f = 0) :
    ∀ u : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) u f = 0 := by
  obtain ⟨m, p, hp⟩ := exists_T_pow f
  have eqn (u : Kˣ) : p.eval (u : K) =
      LaurentPolynomial.eval₂ (RingHom.id K) u f * ((u ^ m : Kˣ) : K) := by
    have hh := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) u) hp
    simpa only [eval₂_toLaurent, Polynomial.eval₂_id, map_mul, eval₂_T_n, Units.val_pow_eq_pow_val] using hh
  have h0 : p = 0 := by
    by_contra hne
    have hinf : ((fun u : Kˣ => (u : K)) '' S).Infinite := hS.image Units.val_injective.injOn
    apply hinf (p.finite_setOfPred_isRoot hne |>.subset ?_)
    rintro _ ⟨u, hu, rfl⟩
    change p.eval (u : K) = 0
    rw [eqn, h u hu, zero_mul]
  intro u
  have hh := eqn u
  rw [h0, Polynomial.eval_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (Units.ne_zero _)

variable {D J : Type*} [Fintype D] [DecidableEq D]

/-- An integer-monomial parametrization, allowing a zero coefficient for a coordinate
    fixed at zero and a torsion coefficient for a translated coset. -/
def param (a : J → K) (E : J → D → ℤ) (x : D → Kˣ) (j : J) : K :=
  a j * ∏ i, ((x i ^ E j i : Kˣ) : K)

theorem param_section (a : J → K) (E : J → D → ℤ)
    (P : MvPolynomial J K) (x : D → Kˣ) (i : D) :
    ∃ f : LaurentPolynomial K, ∀ u : Kˣ,
      LaurentPolynomial.eval₂ (RingHom.id K) u f =
        MvPolynomial.eval (param a E (Function.update x i u)) P := by
  let A (j : J) : K := a j * ∏ d ∈ Finset.univ.erase i, ((x d ^ E j d : Kˣ) : K)
  let v (j : J) : LaurentPolynomial K := LaurentPolynomial.C (A j) * T (E j i)
  refine ⟨MvPolynomial.eval₂ LaurentPolynomial.C v P, fun u => ?_⟩
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext k
    simp [eval₂_C]
  · funext j
    change LaurentPolynomial.eval₂ (RingHom.id K) u (v j) = _
    rw [show v j = LaurentPolynomial.C (A j) * T (E j i) from rfl, eval₂_C_mul_T]
    change A j * ((u ^ E j i : Kˣ) : K) = _
    unfold A param
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Function.update_self]
    have hr :
      (∏ d ∈ Finset.univ.erase i, ((Function.update x i u d ^ E j d : Kˣ) : K)) =
        ∏ d ∈ Finset.univ.erase i, ((x d ^ E j d : Kˣ) : K) := by
      apply Finset.prod_congr rfl
      intro d hd
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
    rw [hr]
    ac_rfl

/-- Coordinatewise continuation from an infinite product grid. -/
theorem eval_eq_zero_of_param_grid (a : J → K) (E : J → D → ℤ)
    (P : MvPolynomial J K) (S : D → Set Kˣ) (hS : ∀ i, (S i).Infinite)
    (h : ∀ x : D → Kˣ, (∀ i, x i ∈ S i) → MvPolynomial.eval (param a E x) P = 0) :
    ∀ x : D → Kˣ, MvPolynomial.eval (param a E x) P = 0 := by
  let Good (A : Finset D) : Prop :=
    ∀ x : D → Kˣ, (∀ i, i ∉ A → x i ∈ S i) → MvPolynomial.eval (param a E x) P = 0
  have allGood : ∀ A : Finset D, Good A := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro x hx
      exact h x (fun i => hx i (Finset.notMem_empty i))
    | @insert i A hi ih =>
      intro x hx
      obtain ⟨f, hf⟩ := param_section a E P x i
      have hzero := laurent_eval_eq_zero_of_infinite (S i) (hS i) f (by
        intro u hu
        rw [hf]
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          simpa using hu
        · rw [Function.update_of_ne he]
          exact hx j (by simp [he,hj]))
      have hfix : Function.update x i (x i) = x := by
        funext j
        by_cases he : j = i
        · subst j; simp
        · exact Function.update_of_ne he _ _
      simpa only [hf, hfix] using hzero (x i)
  intro x
  exact allGood Finset.univ x (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Zariski closure on K-points, expressed by all polynomial vanishing tests. -/
def affineClosure (S : Set (J → K)) : Set (J → K) :=
  {z | ∀ P : MvPolynomial J K, (∀ x ∈ S, MvPolynomial.eval x P = 0) →
    MvPolynomial.eval z P = 0}

/-- Raising the free torus parameters to any positive power leaves the
    affine Zariski closure unchanged. Translation and embedding are fixed. -/
theorem powered_param_affineClosure [CharZero K] (a : J → K) (E : J → D → ℤ)
    (n : ℕ) (hn : n ≠ 0) :
    affineClosure (Set.range (fun x : D → Kˣ => param a E (fun i => x i ^ n))) =
      affineClosure (Set.range (param a E)) := by
  classical
  ext z
  constructor
  · intro hz P hP
    exact hz P (by rintro _ ⟨x, rfl⟩; exact hP _ ⟨fun i => x i ^ n, rfl⟩)
  · intro hz P hP
    apply hz P
    rintro _ ⟨x, rfl⟩
    apply eval_eq_zero_of_param_grid a E P (fun _ => powerGrid n) (fun _ => powerGrid_infinite n hn) _ x
    intro u hu
    choose v hv using hu
    have he : (fun i => v i ^ n) = u := funext hv
    exact hP _ ⟨v, congrArg (param a E) he⟩

#print axioms powerGrid_infinite
#print axioms laurent_eval_eq_zero_of_infinite
#print axioms param_section
#print axioms eval_eq_zero_of_param_grid
#print axioms powered_param_affineClosure
end Nightfall.PoweredClosure
