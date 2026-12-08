import GEQuadraticRealContraction

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]

def padDiagonal (d : I → ℝ) (C : ℝ) (i : I) : ℝ :=
  (d i+(C+1-∑ j,d j)/(Fintype.card I:ℝ))/(C+1)

theorem padded_diagonal_sum (d : I → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ∑ i,padDiagonal d C i = 1 := by
  have hc : 0 < C+1 := by linarith
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold padDiagonal
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (div_eq_iff hc.ne').2
  field_simp
  <;> ring

theorem padded_diagonal_positive (d : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ i,0 ≤ d i) (htrace : ∑ i,d i ≤ C) (i : I) :
    0 < padDiagonal d C i := by
  have hc : 0 < C+1 := by linarith
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hgap : 0 < C+1-∑ j,d j := by linarith
  exact div_pos (add_pos_of_nonneg_of_pos (hd i) (div_pos hgap hn)) hc

theorem qbilin_scale (M : Matrix I I ℝ) (C : ℝ) (x y : I → ℝ) :
    qbilin (fun i j => M i j / C) x y = qbilin M x y / C := by
  unfold qbilin
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A possibly singular nonnegative diagonal certificate of trace at most C
suffices for a real unit-amplitude query realization with bias divided by
C+1. The additive unit of budget pays to make all weights positive. -/
theorem bounded_diagonal_real_query
    (d : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i,0 ≤ d i) (htrace : ∑ i,d i ≤ C)
    (M : Matrix I I ℝ) (hM : ∀ i j,M i j=M j i)
    (hdom : ∀ y : I → ℝ, |qbilin M y y| ≤ ∑ i,d i*(y i)^2) :
    ∃ w : I → ℝ, (∀ i,0 < w i) ∧ (∑ i,w i=1) ∧
      ∃ W : Matrix I I ℝ, (∀ i j,W i j=W j i) ∧
      (∀ v : I → ℝ, |qbilin W v v| ≤ ∑ i,v i^2) ∧
      (∀ x : I → ℝ, (∀ i,x i^2=1) →
        (∑ i,(signedAmplitude w x i)^2)=1 ∧
        qbilin W (signedAmplitude w x) (signedAmplitude w x) = qbilin M x x/(C+1)) := by
  let w := padDiagonal d C
  have hw := padded_diagonal_positive d C hC hd htrace
  have hw1 := padded_diagonal_sum d C hC
  have hc : 0 < C+1 := by linarith
  have hgap : 0 ≤ (C+1-∑ j,d j)/(Fintype.card I:ℝ) :=
    div_nonneg (by linarith) (by positivity)
  let A : Matrix I I ℝ := fun i j => M i j/(C+1)
  have hA (i j : I) : A i j=A j i := by dsimp [A]; rw [hM i j]
  have hscaled (y : I → ℝ) : |qbilin A y y| ≤ ∑ i,w i*(y i)^2 := by
    change |qbilin (fun i j => M i j/(C+1)) y y| ≤ _
    rw [qbilin_scale,abs_div,abs_of_pos hc]
    calc
      _ ≤ (∑ i,d i*(y i)^2)/(C+1) := div_le_div_of_nonneg_right (hdom y) hc.le
      _ = ∑ i,d i/(C+1)*(y i)^2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hgap) hc.le) (sq_nonneg _)
  have hBase := diagonal_domination_real_query w hw hw1 A hA hscaled (fun _ => 1)
    (by intro i; norm_num)
  refine ⟨w,hw,hw1,normalizedQuadratic w A,hBase.1,hBase.2.1,?_⟩
  intro x hx
  have h := diagonal_domination_real_query w hw hw1 A hA hscaled x hx
  refine ⟨h.2.2.1, h.2.2.2.trans ?_⟩
  exact qbilin_scale M (C+1) x x

end
end Nightfall.GEv6.QuadraticTransfer
