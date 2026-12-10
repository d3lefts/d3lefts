import EfronSteinDegree

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.EfronStein Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A J B : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

private theorem core_junta_component_zero (p : J → B → ℝ) (T S : Finset J)
    (f : (J → B) → ℝ) (hf : Nightfall.ProductSpace.EfronStein.DependsOn T f) (h : T.card < S.card)
    (x : J → B) : esComp p S f x = 0 := by
  obtain ⟨i, hi, hiT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra hh
    push_neg at hh
    exact (not_le_of_gt h) (card_le_card hh)
  apply esComp_indep p S f x i hi
  intro z c
  apply hf
  intro j hj
  have hji : j ≠ i := by
    intro e
    subst j
    exact hiT hj
  rw [Function.update_of_ne hji]

/-- v6.1 exact representation: a coordinate-local encoding multiplies
interaction degree by at most its locality. No degree-transfer oracle is
assumed by the corrected core. -/
theorem core_representation_pullback_degree
    (p : J → B → ℝ) (hp : ∀ j, ∑ a,p j a=1)
    (enc : (J → B) → I → A) (L : I → Finset J)
    (b d : ℕ) (hl : ∀ i, (L i).card ≤ b)
    (henc : ∀ i, ∀ y y' : J → B, (∀ j ∈ L i, y j = y' j) → enc y i = enc y' i)
    (f : (I → A) → ℝ) (hf : HasProdDegreeLE f d) :
    HasProdDegreeLE (f ∘ enc) (b*d) := by
  classical
  obtain ⟨c,hc,hrep⟩ := hf
  have he : (f ∘ enc) = fun y =>
      ∑ z : Finset I × (I → A), c z.1 z.2 * indMono z.1 z.2 (enc y) := by
    funext y
    change f (enc y) = _
    rw [hrep (enc y)]
    exact (Fintype.sum_prod_type (fun z : Finset I × (I → A) =>
      c z.1 z.2 * indMono z.1 z.2 (enc y))).symm
  rw [he]
  refine prodDegree_of_esDegree p hp _ _ ?_
  intro S hS x
  rw [esComp_lin]
  apply sum_eq_zero
  intro z _
  by_cases hz : d < z.1.card
  · rw [hc z.1 hz z.2,zero_mul]
  · let T : Finset J := z.1.biUnion L
    have hT : T.card ≤ b*d := by
      calc
        _ ≤ ∑ i ∈ z.1, (L i).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ z.1, b := Finset.sum_le_sum fun i _ => hl i
        _ = z.1.card*b := by simp
        _ ≤ _ := by
          rw [Nat.mul_comm b d]
          exact Nat.mul_le_mul_right b (Nat.le_of_not_gt hz)
    have hdep : Nightfall.ProductSpace.EfronStein.DependsOn T (fun y => indMono z.1 z.2 (enc y)) := by
      intro y y' hh
      unfold indMono
      apply Finset.prod_congr rfl
      intro i hi
      have hloc := henc i y y' (fun j hj => hh j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩))
      rw [hloc]
    rw [core_junta_component_zero p T S _ hdep (hT.trans_lt hS) x,mul_zero]

end
end Nightfall.GEv6
