import GETensorAxisFourier

/-! Exact equality of feasible Wyner-cost and hidden-entropy sets, at
every positive depth and every locality at least three. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.ProductSpace.Mixture
open Nightfall.Route1Polylog
open Nightfall.StructuralInformation.T2UniformParseval

abbrev SecretAt (L : ℕ) := BasisSites L → ZMod 2
abbrev WordAt (L : ℕ) := Sites L → ZMod 2

def axisMatches (L k : ℕ) (p q : WordAt L → ℝ) : Prop :=
  ∀ is : List (Sites L), is.length ≤ k →
    finiteEntropyPush (ambientAxisReadout L is) p =
      finiteEntropyPush (ambientAxisReadout L is) q

private def bitToBinary (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_round_trip (x : ZMod 2) :
    bitToBinary (if x = 0 then false else true) = x := by
  fin_cases x <;> rfl

theorem matching_axis_marginals_give_line_mass (L k : ℕ) (hk : 3 ≤ k)
    (p q : WordAt L → ℝ) (ha : axisMatches L k p q) (a : AxisLine L) :
    oddLineMass L p a = oddLineMass L q a := by
  classical
  let is : List (Sites L) := [onLine L a 0, onLine L a 1, onLine L a 2]
  let φ : (Fin is.length → Bool) → ℝ := fun x =>
    if bitToBinary (x ⟨0,by change 0 < 3; decide⟩) + bitToBinary (x ⟨1,by change 1 < 3; decide⟩) +
        bitToBinary (x ⟨2,by change 2 < 3; decide⟩) ≠ 0 then 1 else 0
  have he (r : WordAt L → ℝ) :
      oddLineMass L r a = ∑ x, finiteEntropyPush (ambientAxisReadout L is) r x * φ x := by
    rw [finite_entropy_push_expectation]
    unfold oddLineMass
    apply Finset.sum_congr rfl
    intro w _
    have hφ : φ (ambientAxisReadout L is w) = (if lineParity L a w ≠ 0 then 1 else 0) := by
      change (if bitToBinary (if w (onLine L a 0) = 0 then false else true) +
        bitToBinary (if w (onLine L a 1) = 0 then false else true) +
        bitToBinary (if w (onLine L a 2) = 0 then false else true) ≠ 0
        then (1 : ℝ) else 0) = _
      simp only [bit_round_trip, lineParity]
      by_cases hp : w (onLine L a 0) + w (onLine L a 1) + w (onLine L a 2) = 0 <;> simp [hp]
    rw [hφ]
    by_cases hz : lineParity L a w = 0 <;> simp [hz]
  rw [he p,he q,ha is (show is.length ≤ k from hk)]

theorem axis_push_at_codeword (L : ℕ) (q : SecretAt L → ℝ) (x : SecretAt L) :
    finiteEntropyPush (evaluate L) q (evaluate L x) = q x := by
  classical
  unfold finiteEntropyPush
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    exact if_neg (fun h => hy (evaluation_injective L h))
  · simp

theorem axis_push_zero_outside (L : ℕ) (q : SecretAt L → ℝ) (w : WordAt L)
    (hw : w ∉ Set.range (evaluate L)) :
    finiteEntropyPush (evaluate L) q w = 0 := by
  classical
  unfold finiteEntropyPush
  apply Finset.sum_eq_zero
  intro x _
  exact if_neg (fun e => hw ⟨x,e⟩)

theorem axis_law_is_push_of_pullback (L : ℕ) (p : WordAt L → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hcheck : ∀ a, oddLineMass L p a = 0) :
    finiteEntropyPush (evaluate L) (fun x => p (evaluate L x)) = p := by
  classical
  funext w
  by_cases hr : w ∈ Set.range (evaluate L)
  · obtain ⟨x,rfl⟩ := hr
    exact axis_push_at_codeword L _ x
  · rw [axis_push_zero_outside L _ w hr]
    symm
    apply le_antisymm _ (hp w)
    by_contra! pos
    apply hr
    exact (axis_parity_iff_evaluation L w).mp (axis_support_of_zero_line_mass L p hp hcheck w pos)

/-- For locality k≥3 the actual Wyner-value set over ambient laws is
identical to the hidden Shannon-value set. Normalizing to bits commutes
with this exact equality. -/
theorem axis_matching_wyner_value_set (L k : ℕ) (hk : 3 ≤ k) (q0 : SecretAt (L+1) → ℝ) :
    {v : ℝ | ∃ p : WordAt (L+1) → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
      axisMatches (L+1) k p (finiteEntropyPush (evaluate (L+1)) q0) ∧ wynerCI p = v} =
    {v : ℝ | ∃ q : SecretAt (L+1) → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      (∀ f : SecretAt (L+1), InTensorRankBall (L+1) k f →
        walshReal q (axisFrequency (L+1) f) = walshReal q0 (axisFrequency (L+1) f)) ∧
      entropy q = v} := by
  classical
  ext v
  constructor
  · rintro ⟨p,hp,hp1,hm,hv⟩
    have ho (a : AxisLine (L+1)) : oddLineMass (L+1) p a = 0 :=
      (matching_axis_marginals_give_line_mass (L+1) k hk _ _ hm a).trans
        (axis_eval_reference_zero_line_mass (L+1) q0 a)
    let q : SecretAt (L+1) → ℝ := fun x => p (evaluate (L+1) x)
    have he : finiteEntropyPush (evaluate (L+1)) q = p :=
      axis_law_is_push_of_pullback (L+1) p hp ho
    have htot := finite_entropy_push_total (evaluate (L+1)) q
    rw [he,hp1] at htot
    refine ⟨q,fun x => hp _,htot.symm,?_,(axis_matching_law_wyner_entropy L p hp hp1 ho).symm.trans hv⟩
    apply (tensor_axis_marginal_match_iff_rank_ball_moments (L+1) k q q0).mp
    intro is hi
    rw [he]
    exact hm is hi
  · rintro ⟨q,hq,hq1,hm,hv⟩
    let p := finiteEntropyPush (evaluate (L+1)) q
    have hp := finite_entropy_push_nonnegative (evaluate (L+1)) q hq
    have hpt := (finite_entropy_push_total (evaluate (L+1)) q).trans hq1
    refine ⟨p,hp,hpt,
      (tensor_axis_marginal_match_iff_rank_ball_moments (L+1) k q q0).mpr hm,?_⟩
    have he := axis_matching_law_wyner_entropy L p hp hpt
      (axis_eval_reference_zero_line_mass (L+1) q)
    have hq' : (fun x => p (evaluate (L+1) x)) = q := funext (axis_push_at_codeword (L+1) q)
    rw [hq',hv] at he
    exact he

end Nightfall.GEv6.TensorAxis
