import GESlowLeakInjectionLossDegree
import Route1ReciprocalAtom
import LocalMomentRisk

namespace Nightfall.GEv6
open Finset Polynomial Nightfall.Route1ReciprocalAtom Nightfall.LocalMomentRisk
open Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Reciprocal-key-count polynomial for one indicator pattern. The
denominator is the number of ordered distinct alphabet labels. -/
def injectionAtomPoly (S : Finset I) (a : I → A) : Polynomial ℝ :=
  if S = ∅ then 1 else
    C ((∏ i ∈ range (S.image a).card, ((Fintype.card A : ℝ)-(i:ℝ)))⁻¹) *
      reciprocalAtom (S.image a).card S.card

theorem injection_atom_natDegree (S : Finset I) (a : I → A) :
    (injectionAtomPoly S a).natDegree ≤ S.card-1 := by
  by_cases hS : S = ∅
  · simp [injectionAtomPoly,hS]
  · rw [injectionAtomPoly,if_neg hS]
    have hpos : 0 < (S.image a).card :=
      Finset.card_pos.mpr ((Finset.nonempty_iff_ne_empty.mpr hS).image a)
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (reciprocalAtom_natDegree_le _ _ hpos Finset.card_image_le)

/-- Assemble the entire degree-k test over a signed finite linear
combination. Only the individual atom moment identities are hypotheses;
the saving of one degree on the whole expectation is derived. -/
theorem injection_test_reciprocal_polynomial
    (μ : ℕ → (I → A) → ℝ) (ν : (I → A) → ℝ)
    (atomsR : ∀ r : ℕ, 0 < r → ∀ S : Finset I, ∀ a : I → A,
      (injectionAtomPoly S a).eval ((r:ℝ)⁻¹) = expectation (μ r) (indMono S a))
    (atoms0 : ∀ S : Finset I, ∀ a : I → A,
      (injectionAtomPoly S a).eval 0 = expectation ν (indMono S a))
    (g : (I → A) → ℝ) (k : ℕ) (hg : HasProdDegreeLE g k) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k-1 ∧
      P.eval 0 = expectation ν g ∧
      ∀ r : ℕ, 0 < r → P.eval ((r:ℝ)⁻¹) = expectation (μ r) g := by
  classical
  obtain ⟨b,hb,hg⟩ := hg
  let P : Polynomial ℝ := ∑ S : Finset I, ∑ a : I → A, C (b S a)*injectionAtomPoly S a
  have hP : P.natDegree ≤ k-1 := by
    unfold P
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro S _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a _
    by_cases hS : S.card ≤ k
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((injection_atom_natDegree S a).trans (Nat.sub_le_sub_right hS 1))
    · simp [hb S (lt_of_not_ge hS) a]
  have heval (s : ℝ) (w : (I → A) → ℝ)
      (hw : ∀ S : Finset I, ∀ a : I → A,
        (injectionAtomPoly S a).eval s = expectation w (indMono S a)) :
      P.eval s = expectation w g := by
    have hg' : g = fun x => ∑ S : Finset I, ∑ a : I → A, b S a*indMono S a x := funext hg
    rw [hg',expectation_sum]
    change (Polynomial.evalRingHom s) P = _
    dsimp only [P]
    rw [map_sum]
    apply sum_congr rfl
    intro S _
    rw [map_sum,expectation_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul]
    change (C (b S a)).eval s * (injectionAtomPoly S a).eval s = _
    rw [Polynomial.eval_C,hw]
    unfold expectation
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  exact ⟨P,hP,heval 0 ν atoms0,fun r hr => heval _ _ (atomsR r hr)⟩

/-- For a probability law the bounded tests produce a polynomial in
[0,1] on all required grid points. Here the classical interpolation
inequality is explicitly imported, not added as an axiom. -/
theorem injection_expectation_gap_of_grid
    (μ : ℕ → (I → A) → ℝ) (ν : (I → A) → ℝ)
    (hμ0 : ∀ (r : ℕ) x, 0 ≤ μ r x) (hμ1 : ∀ r, ∑ x, μ r x = 1)
    (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (atomsR : ∀ r : ℕ, 0 < r → ∀ S : Finset I, ∀ a : I → A,
      (injectionAtomPoly S a).eval ((r:ℝ)⁻¹) = expectation (μ r) (indMono S a))
    (atoms0 : ∀ S : Finset I, ∀ a : I → A,
      (injectionAtomPoly S a).eval 0 = expectation ν (indMono S a))
    (k : ℕ) (a : ℕ) (ha : 0 < a)
    (grid : ∀ P : Polynomial ℝ, P.natDegree ≤ k-1 →
      (0 ≤ P.eval 0 ∧ P.eval 0 ≤ 1) →
      (∀ r : ℕ, 0 < r → (0 ≤ P.eval ((r:ℝ)⁻¹) ∧ P.eval ((r:ℝ)⁻¹) ≤ 1)) →
      |P.eval ((a:ℝ)⁻¹)-P.eval 0| ≤ Real.pi^2*((k-1:ℕ):ℝ)^3/(6*(a:ℝ)))
    (g : (I → A) → ℝ) (hg : HasProdDegreeLE g k) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |expectation (μ a) g-expectation ν g| ≤ Real.pi^2*((k-1:ℕ):ℝ)^3/(6*(a:ℝ)) := by
  obtain ⟨P,hP,h0,hR⟩ := injection_test_reciprocal_polynomial μ ν atomsR atoms0 g k hg
  have hrisk (w : (I → A) → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x,w x=1) :
      0 ≤ expectation w g ∧ expectation w g ≤ 1 := by
    unfold expectation
    refine ⟨sum_nonneg (fun x _ => mul_nonneg (hw0 x) (hb x).1),?_⟩
    calc
      _ ≤ ∑ x,w x*1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hw0 x)
      _ = 1 := by simpa only [mul_one] using hw1
  have hz : 0 ≤ P.eval 0 ∧ P.eval 0 ≤ 1 := by rw [h0]; exact hrisk ν hν0 hν1
  have hq (r : ℕ) (hr : 0 < r) :
      0 ≤ P.eval ((r:ℝ)⁻¹) ∧ P.eval ((r:ℝ)⁻¹) ≤ 1 := by
    rw [hR r hr]
    exact hrisk (μ r) (hμ0 r) (hμ1 r)
  have h := grid P hP hz hq
  rwa [hR a ha, h0] at h

end
end Nightfall.GEv6
