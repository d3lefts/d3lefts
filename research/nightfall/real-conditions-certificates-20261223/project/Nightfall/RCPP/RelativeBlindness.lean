import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Relative blindness of local marginals (RCPP Proposition 3.2)

Binary words `Fin n → ZMod 2`; a code `C` and a subcode `W ≤ C` (the image of a logical
subspace). A code-space operator is a kernel `ρ u v` vanishing unless `u, v ∈ C`. Its
`W`-coset dephasing keeps `ρ u v` only when `u - v ∈ W`. The marginal on a site set `A`
sums `ρ` over pairs that agree off `A`.

* `marg_dephase_eq`: if every word of `C \ W` has weight `> k` and `|A| ≤ k`, the dephased
  operator has the same `A`-marginal as `ρ` (for every operator, positive or not).
* `marg_dephase_ne`: for `g ∈ C \ W`, the operator `ρ_g` of `(|0⟩ + |g⟩)/√2` and its dephasing
  have different marginals on `A = supp g`. So the order `d_rel` sees cross-coset coherence.
-/

open Finset

namespace Nightfall.RCPP

variable {n : ℕ}

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Support of a word. -/
def supp (g : Word n) : Finset (Fin n) := univ.filter fun i => g i ≠ 0

/-- Hamming weight. -/
def wt (g : Word n) : ℕ := (supp g).card

open Classical in
/-- Marginal entry on the site set `A` (patterns `x, y` read on `A`; off `A` summed). -/
noncomputable def marg {R : Type*} [AddCommMonoid R] (A : Finset (Fin n))
    (ρ : Word n → Word n → R) (x y : Word n) : R :=
  ∑ z ∈ univ.filter (fun z : Word n => ∀ i ∈ A, z i = 0), ρ (A.piecewise x z) (A.piecewise y z)

open Classical in
/-- Dephasing across the cosets of `W`. -/
noncomputable def dephase {R : Type*} [Zero R] (W : AddSubgroup (Word n))
    (ρ : Word n → Word n → R) : Word n → Word n → R :=
  fun u v => if u - v ∈ W then ρ u v else 0

theorem wt_sub_le_of_agree {A : Finset (Fin n)} {u v : Word n}
    (h : ∀ i ∉ A, u i = v i) : wt (u - v) ≤ A.card := by
  apply card_le_card
  intro i hi
  simp only [supp, mem_filter, mem_univ, true_and, Pi.sub_apply] at hi
  by_contra hiA
  exact hi (by rw [h i hiA, sub_self])

open Classical in
theorem piecewise_agree (A : Finset (Fin n)) (x y z : Word n) :
    ∀ i ∉ A, A.piecewise x z i = A.piecewise y z i := by
  intro i hi; simp [Finset.piecewise, hi]

/-- **Relative blindness.** Below the relative distance, local marginals cannot see
coherence between different cosets of `W`. -/
theorem marg_dephase_eq {R : Type*} [AddCommMonoid R] (C W : AddSubgroup (Word n))
    (k : ℕ) (hdist : ∀ g ∈ C, g ∉ W → k < wt g)
    (ρ : Word n → Word n → R) (hsupp : ∀ u v, ρ u v ≠ 0 → u ∈ C ∧ v ∈ C)
    (A : Finset (Fin n)) (hA : A.card ≤ k) (x y : Word n) :
    marg A (dephase W ρ) x y = marg A ρ x y := by
  classical
  unfold marg
  refine sum_congr rfl fun z _ => ?_
  set u := A.piecewise x z
  set v := A.piecewise y z
  unfold dephase
  split_ifs with hW
  · rfl
  · by_contra hne
    obtain ⟨hu, hv⟩ := hsupp u v (Ne.symm hne)
    have hC : u - v ∈ C := C.sub_mem hu hv
    have h1 := hdist _ hC hW
    have h2 : wt (u - v) ≤ A.card := wt_sub_le_of_agree (u := u) (v := v) (piecewise_agree A x y z)
    omega

open Classical in
/-- The kernel of the pure state `(|0⟩ + |g⟩)/√2` (unnormalized entries `1/2`). -/
noncomputable def pairState (g : Word n) : Word n → Word n → ℚ :=
  fun u v => if (u = 0 ∨ u = g) ∧ (v = 0 ∨ v = g) then 1 / 2 else 0

theorem pairState_supp (C : AddSubgroup (Word n)) {g : Word n} (hg : g ∈ C) :
    ∀ u v, pairState g u v ≠ 0 → u ∈ C ∧ v ∈ C := by
  classical
  intro u v h
  unfold pairState at h
  split_ifs at h with hc
  · obtain ⟨hu | hu, hv | hv⟩ := hc <;> subst hu <;> subst hv <;>
      exact ⟨by first | exact C.zero_mem | exact hg, by first | exact C.zero_mem | exact hg⟩
  · exact absurd rfl h

theorem zmod2_neg (a : ZMod 2) : -a = a := ZMod.neg_eq_self_mod_two a

/-- **Visibility at the relative distance.** For `g ∈ C \ W`, the state `(|0⟩+|g⟩)/√2` and
its `W`-coset dephasing differ in their marginal on `supp g`, a set of size `wt g`. -/
theorem marg_dephase_ne (W : AddSubgroup (Word n)) {g : Word n} (hgW : g ∉ W) :
    marg (supp g) (dephase W (pairState g)) 0 g ≠ marg (supp g) (pairState g) 0 g := by
  classical
  have hg0 : g ≠ 0 := fun h => hgW (h ▸ W.zero_mem)
  -- off supp g, g vanishes
  have hoff : ∀ i ∉ supp g, g i = 0 := by
    intro i hi; simpa [supp] using hi
  -- the dephased marginal vanishes
  have hdep : marg (supp g) (dephase W (pairState g)) 0 g = 0 := by
    unfold marg
    refine sum_eq_zero fun z hz => ?_
    have hz' : ∀ i ∈ supp g, z i = 0 := (mem_filter.mp hz).2
    have hdiff : (supp g).piecewise (0 : Word n) z - (supp g).piecewise g z = g := by
      funext i
      by_cases hi : i ∈ supp g
      · simp [Finset.piecewise, hi]
      · simp [Finset.piecewise, hi, hoff i hi]
    unfold dephase
    rw [hdiff, ite_eq_right_iff.mpr (fun h => absurd h hgW)]
  -- the original marginal is at least the `z = 0` term, which is `1/2`
  have hpos : (0 : ℚ) < marg (supp g) (pairState g) 0 g := by
    unfold marg
    have hmem : (0 : Word n) ∈ univ.filter (fun z : Word n => ∀ i ∈ supp g, z i = 0) := by
      simp
    have hterm : pairState g ((supp g).piecewise 0 0) ((supp g).piecewise g 0) = 1 / 2 := by
      have e1 : (supp g).piecewise (0 : Word n) 0 = 0 := by
        funext i; simp [Finset.piecewise]
      have e2 : (supp g).piecewise g (0 : Word n) = g := by
        funext i
        by_cases hi : i ∈ supp g
        · simp [Finset.piecewise, hi]
        · simp [Finset.piecewise, hi, hoff i hi]
      rw [e1, e2]; unfold pairState; simp
    have hnn : ∀ z ∈ univ.filter (fun z : Word n => ∀ i ∈ supp g, z i = 0),
        (0 : ℚ) ≤ pairState g ((supp g).piecewise 0 z) ((supp g).piecewise g z) := by
      intro z _; unfold pairState; split_ifs <;> norm_num
    have := single_le_sum hnn hmem
    rw [hterm] at this
    linarith
  rw [hdep]; exact ne_of_lt hpos

end Nightfall.RCPP
