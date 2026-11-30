import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 20000000

def colorOK {I : Type*} (k : ℕ) (U : Fin k → Finset I)
    (c : I → Fin k) : Prop :=
  ∀ j, ∀ i ∈ U j, c i = j

def tupleDisjoint {I : Type*} [DecidableEq I] {k : ℕ}
    (U : Fin k → Finset I) : Prop :=
  ∀ j l, j ≠ l → Disjoint (U j) (U l)

private theorem color_implies_disjoint {I : Type*} [DecidableEq I] {k : ℕ}
    (U : Fin k → Finset I) (c : I → Fin k) (hc : colorOK k U c) :
    tupleDisjoint U := by
  intro j l hjl
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hjl ((hc j i hi).symm.trans (hc l i hj))

private theorem color_count {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (U : Fin k → Finset I) (hU : tupleDisjoint U) :
    ((univ : Finset (I → Fin k)).filter (colorOK k U)).card =
      k ^ (Fintype.card I - ∑ j, (U j).card) := by
  classical
  let V : Finset I := univ.biUnion U
  have hV : V.card = ∑ j, (U j).card := by
    apply Finset.card_biUnion
    intro j _ l _ hjl
    exact hU j l hjl
  have hex (i : I) (hi : i ∈ V) : ∃ j, i ∈ U j := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact ⟨j,hj⟩
  let forced (i : I) (hi : i ∈ V) : Fin k := Classical.choose (hex i hi)
  have hforced (i : I) (hi : i ∈ V) (j : Fin k) (hj : i ∈ U j) :
      forced i hi = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hU (forced i hi) j hn)
      (Classical.choose_spec (hex i hi)) hj
  let e : {c : I → Fin k // colorOK k U c} ≃ ((Vᶜ : Finset I) → Fin k) := {
    toFun := fun c i => c.val i.val
    invFun := fun g => ⟨fun i => if hi : i ∈ V then forced i hi else
      g ⟨i,Finset.mem_compl.mpr hi⟩, by
        intro j i hi
        have h : i ∈ V := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hi⟩
        simp only [dif_pos h]
        exact hforced i h j hi⟩
    left_inv := by
      intro c
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ V
      · simp only [dif_pos hi]
        exact (c.property (forced i hi) i (Classical.choose_spec (hex i hi))).symm
      · simp only [dif_neg hi]
    right_inv := by
      intro g
      funext i
      have h : i.val ∉ V := Finset.mem_compl.mp i.property
      simp only [dif_neg h] }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, hV] at h
  exact h

-- The argument is valid for arbitrary scalar weights, in particular each
-- ordered product of local operators evaluated on a polynomial at a cube point.
-- The set T can restrict to prescribed sizes, connected supports, and any
-- additional deterministic restrictions independently of the coloring.
theorem colored_operator_identity {I : Type*} [Fintype I] [DecidableEq I]
    (k v : ℕ) (hk : 0 < k)
    (T : Finset (Fin k → Finset I))
    (hsize : ∀ U ∈ T, ∑ j, (U j).card = v)
    (w : (Fin k → Finset I) → ℝ) :
    (∑ U ∈ T, if tupleDisjoint U then w U else 0) =
      (k:ℝ)^v *
        ((∑ c : I → Fin k, ∑ U ∈ T, if colorOK k U c then w U else 0) /
          (k:ℝ)^Fintype.card I) := by
  classical
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (k:ℝ)^Fintype.card I ≠ 0 := pow_ne_zero _ (ne_of_gt hkR)
  have he : (∑ c : I → Fin k, ∑ U ∈ T,
      if colorOK k U c then w U else 0) =
        ∑ U ∈ T, ∑ c : I → Fin k, if colorOK k U c then w U else 0 := by
    exact Finset.sum_comm
  rw [he, ← Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hd : tupleDisjoint U
  · rw [if_pos hd, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [color_count U hd, hsize U hU, Nat.cast_pow]
    have hv : v ≤ Fintype.card I := by
      have h : (univ.biUnion U).card = ∑ j, (U j).card := by
        apply Finset.card_biUnion
        intro j _ l _ hjl
        exact hd j l hjl
      rw [hsize U hU] at h
      rw [← h]
      exact Finset.card_le_univ _
    have hp : (k:ℝ)^v * (k:ℝ)^(Fintype.card I-v) =
        (k:ℝ)^Fintype.card I := by
      rw [← pow_add, Nat.add_sub_of_le hv]
    rw [← mul_div_assoc, ← mul_assoc, hp]
    field_simp [hn]
  · rw [if_neg hd]
    have hz : (∑ c : I → Fin k, if colorOK k U c then w U else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      exact if_neg (fun hc => hd (color_implies_disjoint U c hc))
    rw [hz, zero_div, mul_zero]

end
end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.colored_operator_identity
