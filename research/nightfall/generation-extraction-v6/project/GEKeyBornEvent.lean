import GEKeyBornLaw
import GEKeyBornCopies
import GEKeyEffectVariance

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : Type} [Fintype K] [DecidableEq K]

def binaryKeyEffect {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (S : Finset K) (a : Bool) : Matrix D D ℂ :=
  ∑ k, if decide (k ∈ S) = a then E k else 0

theorem binary_key_effect_true {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (S : Finset K) :
    binaryKeyEffect E S true = keyCoarsening E S := by
  rw [key_coarsening_eq_indicator]
  unfold binaryKeyEffect
  simp

theorem binary_key_effect_total {D : Type*} [Fintype D] [DecidableEq D]
    (E : K → Matrix D D ℂ) (S : Finset K) :
    binaryKeyEffect E S true + binaryKeyEffect E S false = ∑ k, E k := by
  unfold binaryKeyEffect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k ∈ S <;> simp [hk]

theorem born_positive_trace_real (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosDef) (E : Matrix I I ℂ) (F : Matrix J J ℂ)
    (hE : E.PosSemidef) (hF : F.PosSemidef) :
    jointTrace ρ E F = ((jointTrace ρ E F).re : ℂ) := by
  have h := (RCLike.nonneg_iff.mp (born_pair_nonnegative hρ (hE.kronecker hF))).2
  rw [RCLike.im_eq_complex_im] at h
  apply Complex.ext
  · simp
  · simpa [jointTrace] using h

/-- The actual coarse quantum effects give the two classical event
marginals and the common event probability. No independence is assumed. -/
theorem born_key_event_statistics (ρ : Matrix (I × J) (I × J) ℂ)
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) (E : K → Matrix I I ℂ)
    (F : K → Matrix J J ℂ)
    (hE : ∀ k, (E k).PosSemidef) (hF : ∀ k, (F k).PosSemidef)
    (e : ∑ k, E k = 1) (f : ∑ k, F k = 1) (S : Finset K) :
    let T := keyEventOfLaw (bornKeyLaw ρ E F)
      (born_key_law_nonnegative ρ hρ E F hE hF)
      (born_key_law_normalized ρ ht E F e f) S
    jointTrace ρ (keyCoarsening E S) 1 = (T.left : ℂ) ∧
    jointTrace ρ 1 (keyCoarsening F S) = (T.right : ℂ) ∧
    (jointTrace ρ (keyCoarsening E S) (keyCoarsening F S)).re = T.yesYes := by
  let T := keyEventOfLaw (bornKeyLaw ρ E F)
    (born_key_law_nonnegative ρ hρ E F hE hF)
    (born_key_law_normalized ρ ht E F e f) S
  let A := binaryKeyEffect E S true
  let B := binaryKeyEffect F S true
  have hA : A = keyCoarsening E S := binary_key_effect_true E S
  have hB : B = keyCoarsening F S := binary_key_effect_true F S
  have ha : A.PosSemidef := hA.symm ▸ (key_coarsening_positive E hE e S).1
  have hb : B.PosSemidef := hB.symm ▸ (key_coarsening_positive F hF f S).1
  have hcell (x y : Bool) : eventCell (bornKeyLaw ρ E F) S x y =
      (jointTrace ρ (binaryKeyEffect E S x) (binaryKeyEffect F S y)).re :=
    born_event_cell_eq ρ E F S x y
  have hel : A + binaryKeyEffect E S false = 1 :=
    (binary_key_effect_total E S).trans e
  have hfr : B + binaryKeyEffect F S false = 1 :=
    (binary_key_effect_total F S).trans f
  have hL : T.left = (jointTrace ρ A 1).re := by
    change eventCell (bornKeyLaw ρ E F) S true true +
      eventCell (bornKeyLaw ρ E F) S true false = _
    rw [hcell true true, hcell true false, ← Complex.add_re,
      ← joint_trace_add_right, hfr]
  have hR : T.right = (jointTrace ρ 1 B).re := by
    change eventCell (bornKeyLaw ρ E F) S true true +
      eventCell (bornKeyLaw ρ E F) S false true = _
    rw [hcell true true, hcell false true, ← Complex.add_re,
      ← joint_trace_add_left, hel]
  change jointTrace ρ (keyCoarsening E S) 1 = (T.left : ℂ) ∧
    jointTrace ρ 1 (keyCoarsening F S) = (T.right : ℂ) ∧
    (jointTrace ρ (keyCoarsening E S) (keyCoarsening F S)).re = T.yesYes
  rw [← hA, ← hB]
  exact ⟨(born_positive_trace_real ρ hρ A 1 ha Matrix.PosSemidef.one).trans
      (congrArg ((↑) : ℝ → ℂ) hL.symm),
    (born_positive_trace_real ρ hρ 1 B Matrix.PosSemidef.one hb).trans
      (congrArg ((↑) : ℝ → ℂ) hR.symm),
    (hcell true true).symm⟩
end
end Nightfall.GEv6.FullRank
