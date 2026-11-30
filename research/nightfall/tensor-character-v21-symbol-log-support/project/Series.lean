import LogModels
import Square

namespace Nightfall.TensorCharacterV21.RealSeries
open Finset
set_option maxHeartbeats 10000000
theorem gradedMonomial_mul {I : Type*} [DecidableEq I] (S T : Finset I)
    (a b : ℝ) (hd : Disjoint S T) :
    gradedMonomial S a * gradedMonomial T b = gradedMonomial (S ∪ T) (a*b) := by
  classical
  unfold gradedMonomial
  rw [PowerSeries.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial,
    squareIndex_union S T hd,Finset.card_union_of_disjoint hd]

theorem wSeries_squareCoeff {I : Type*} [DecidableEq I]
    (w : Finset I → ℝ) (S U : Finset I) (h : U ⊆ S) :
    squareCoeff (wSeries w S) U = w U := by
  classical
  unfold squareCoeff wSeries
  simp only [map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single U]
  · simp [gradedMonomial,PowerSeries.coeff_monomial,MvPolynomial.coeff_monomial]
  · intro V _ hV
    have hi : squareIndex V ≠ squareIndex U := fun h => hV (squareIndex_injective h)
    by_cases hn : U.card = V.card
    · simp [gradedMonomial,PowerSeries.coeff_monomial,hn,MvPolynomial.coeff_monomial,hi,Ne.symm hi]
    · simp [gradedMonomial,PowerSeries.coeff_monomial,hn]
  · intro hnot
    exact False.elim (hnot (Finset.mem_powerset.mpr h))

theorem wSeries_homogeneous {I : Type*} [DecidableEq I]
    (w : Finset I → ℝ) (S : Finset I) :
    SquareHomogeneous (wSeries w S) := by
  classical
  intro n U hn
  unfold wSeries
  simp only [map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro V _
  by_cases h : n = V.card
  · have hi : squareIndex V ≠ squareIndex U := by
      intro he
      have hv := squareIndex_injective he
      exact hn (h.trans (congrArg Finset.card hv))
    simp [gradedMonomial,PowerSeries.coeff_monomial,h,MvPolynomial.coeff_monomial,hi]
  · simp [gradedMonomial,PowerSeries.coeff_monomial,h]

theorem graded_product_squareCoeff {I : Type*} [DecidableEq I]
    (F G : PowerSeries (MvPolynomial I ℝ))
    (hF : SquareHomogeneous F) (hG : SquareHomogeneous G) (S : Finset I) :
    squareCoeff (F*G) S =
      ∑ U ∈ S.powerset, squareCoeff F U * squareCoeff G (S \ U) := by
  classical
  unfold squareCoeff
  rw [PowerSeries.coeff_mul]
  simp only [MvPolynomial.coeff_sum]
  simp_rw [coeff_mul_squarefree]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub := Finset.mem_powerset.mp hU
  have hcard : U.card+(S \ U).card = S.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rw [Finset.sum_eq_single (U.card,(S \ U).card)]
  · intro z hz hne
    have hz' := Finset.mem_antidiagonal.mp hz
    by_cases hp : z.1 = U.card
    · have hq : z.2 ≠ (S \ U).card := by
        intro hq
        exact hne (Prod.ext hp hq)
      rw [hG _ _ hq,mul_zero]
    · rw [hF _ _ hp,zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_antidiagonal.mpr hcard))

theorem squareHomogeneous_mul {I : Type*} [DecidableEq I]
    (F G : PowerSeries (MvPolynomial I ℝ))
    (hF : SquareHomogeneous F) (hG : SquareHomogeneous G) :
    SquareHomogeneous (F*G) := by
  classical
  intro n S hn
  rw [PowerSeries.coeff_mul]
  simp only [MvPolynomial.coeff_sum]
  simp_rw [coeff_mul_squarefree]
  apply Finset.sum_eq_zero
  intro z hz
  have hz' := Finset.mem_antidiagonal.mp hz
  apply Finset.sum_eq_zero
  intro U hU
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hU)
  by_cases hp : z.1 = U.card
  · have hq : z.2 ≠ (S \ U).card := by omega
    rw [hG _ _ hq,mul_zero]
  · rw [hF _ _ hp,zero_mul]

theorem wSeries_factor {I : Type*} [DecidableEq I]
    (w : Finset I → ℝ) (A B : Finset I) (hd : Disjoint A B)
    (hw : ∀ U ⊆ A, ∀ V ⊆ B, w (U ∪ V) = w U*w V) :
    wSeries w (A ∪ B) = wSeries w A * wSeries w B := by
  classical
  unfold wSeries
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_product' ]
  refine Finset.sum_bij (fun U _ => (U ∩ A,U ∩ B)) ?_ ?_ ?_ ?_
  · intro U _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro U hU V hV he
    have hu : U = U ∩ A ∪ U ∩ B := by
      ext i
      have h := Finset.mem_powerset.mp hU
      constructor
      · intro hi
        rcases Finset.mem_union.mp (h hi) with hA | hB
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hA⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hB⟩))
      · intro hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (Finset.mem_inter.mp hi).1
        · exact (Finset.mem_inter.mp hi).1
    have hv : V = V ∩ A ∪ V ∩ B := by
      ext i
      have h := Finset.mem_powerset.mp hV
      constructor
      · intro hi
        rcases Finset.mem_union.mp (h hi) with hA | hB
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hA⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hB⟩))
      · intro hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (Finset.mem_inter.mp hi).1
        · exact (Finset.mem_inter.mp hi).1
    rw [hu,hv]
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro z hz
    obtain ⟨hU,hV⟩ := Finset.mem_product.mp hz
    have hA := Finset.mem_powerset.mp hU
    have hB := Finset.mem_powerset.mp hV
    refine ⟨z.1 ∪ z.2,Finset.mem_powerset.mpr ?_,Prod.ext ?_ ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union.mpr (Or.inl (hA hi))
      · exact Finset.mem_union.mpr (Or.inr (hB hi))
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,hAi⟩
        rcases hi with hi | hi
        · exact hi
        · exact False.elim (Finset.disjoint_left.mp hd hAi (hB hi))
      · intro hi; exact ⟨Or.inl hi,hA hi⟩
    · ext i
      simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨hi,hBi⟩
        rcases hi with hi | hi
        · exact False.elim (Finset.disjoint_left.mp hd (hA hi) hBi)
        · exact hi
      · intro hi; exact ⟨Or.inr hi,hB hi⟩
  · intro U hU
    have hdecomp : U ∩ A ∪ U ∩ B = U := by
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact (Finset.mem_inter.mp hi).1
        · exact (Finset.mem_inter.mp hi).1
      · intro hi
        rcases Finset.mem_union.mp (Finset.mem_powerset.mp hU hi) with hA | hB
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hi,hA⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hi,hB⟩))
    have hdis : Disjoint (U ∩ A) (U ∩ B) :=
      hd.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [gradedMonomial_mul _ _ _ _ hdis,← hw _ Finset.inter_subset_right _ Finset.inter_subset_right,hdecomp]

end Nightfall.TensorCharacterV21.RealSeries
