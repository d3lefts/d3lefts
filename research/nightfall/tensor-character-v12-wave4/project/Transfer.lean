import Models

namespace Nightfall.TensorCharacterV12.Wave4
open Finset
set_option maxHeartbeats 10000000
theorem normalized_loss_range (P G W : ℝ) (hp : 0 ≤ P ∧ P ≤ 1)
    (hW : 0 ≤ W) (hg : |G| ≤ W) :
    0 ≤ (P-G)^2/(1+W)^2 ∧ (P-G)^2/(1+W)^2 ≤ 1 := by
  have hden : 0 < (1+W)^2 := by positivity
  have hp' : |P| ≤ 1 := by simpa [abs_of_nonneg hp.1] using hp.2
  have hb : |P-G| ≤ 1+W := by
    calc
      _ ≤ |P|+|G| := by simpa using abs_sub_le P 0 G
      _ ≤ _ := add_le_add hp' hg
  constructor
  · exact div_nonneg (sq_nonneg _) hden.le
  · apply (div_le_iff₀ hden).2
    rw [one_mul]
    have h := mul_le_mul hb hb (abs_nonneg _) (by linarith : 0 ≤ 1+W)
    nlinarith [sq_abs (P-G)]

theorem risk_discrepancy_transfer {X : Type*} [Fintype X]
    (mu nu P G : X → ℝ) (W r D : ℝ) (hW : 0 ≤ W)
    (hmu : ∑ x, mu x*(P x-G x)^2 ≤ r)
    (hdisc : |(∑ x, nu x*((P x-G x)^2/(1+W)^2)) -
      (∑ x, mu x*((P x-G x)^2/(1+W)^2))| ≤ D) :
    ∑ x, nu x*(P x-G x)^2 ≤ r+(1+W)^2*D := by
  have hden : 0 < (1+W)^2 := by positivity
  have hu := (abs_le.mp hdisc).2
  have h1 : (∑ x, nu x*((P x-G x)^2/(1+W)^2)) =
      (∑ x, nu x*(P x-G x)^2)/(1+W)^2 := by
    simp only [mul_div_assoc,Finset.sum_div]
  have h2 : (∑ x, mu x*((P x-G x)^2/(1+W)^2)) =
      (∑ x, mu x*(P x-G x)^2)/(1+W)^2 := by
    simp only [mul_div_assoc,Finset.sum_div]
  rw [h1,h2,← sub_div] at hu
  have h := (div_le_iff₀ hden).mp hu
  linarith only [h,hmu,show D*(1+W)^2 = (1+W)^2*D by ring]

theorem weighted_markov {X : Type*} [Fintype X] (p E : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (eps delta : ℝ) (heps : 0 < eps)
    (hr : ∑ x, p x*(E x)^2 ≤ eps^2*delta) :
    ∑ x ∈ univ.filter (fun x => eps < |E x|), p x ≤ delta := by
  classical
  let A := (univ : Finset X).filter (fun x => eps < |E x|)
  have ht : eps^2*(∑ x ∈ A,p x) ≤ ∑ x ∈ A,p x*(E x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hsq : eps^2 ≤ (E x)^2 := by
      nlinarith [sq_abs (E x),abs_nonneg (E x)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (hp x)]
  have hsub : ∑ x ∈ A,p x*(E x)^2 ≤ ∑ x,p x*(E x)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun x _ _ => mul_nonneg (hp x) (sq_nonneg _))
  change ∑ x ∈ A,p x ≤ delta
  by_contra! h
  have hlt := mul_lt_mul_of_pos_left h (by positivity : 0 < eps^2)
  exact (not_lt_of_ge (ht.trans (hsub.trans hr))) hlt

end Nightfall.TensorCharacterV12.Wave4
