import GETaskPricingMonotone

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section
variable {X Z : Type*} [Fintype X] [Nonempty X] [Fintype Z] [DecidableEq X]

def centerMarginal (P : X × Z → ℝ) (z : Z) : ℝ := ∑ x, P (x,z)

def taskIndependentLaw (P : X × Z → ℝ) (v : X × Z) : ℝ :=
  centerMarginal P v.2 / (Fintype.card X : ℝ)

theorem task_independent_total (P : X × Z → ℝ) (hP : ∑ v, P v = 1) :
    ∑ v, taskIndependentLaw P v = 1 := by
  have hN : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : ∑ z, centerMarginal P z = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hP
    exact hP
  unfold taskIndependentLaw
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [mul_div_cancel₀ _ hN]
  exact hz

theorem task_information_nonnegative (P : X × Z → ℝ) (hP : ∀ v, 0 ≤ P v)
    (ht : ∑ v, P v = 1) :
    0 ≤ Nightfall.GEv6.Extraction.klDiv P (taskIndependentLaw P) := by
  have hQ (v : X × Z) : 0 ≤ taskIndependentLaw P v :=
    div_nonneg (Finset.sum_nonneg (fun x _ => hP _)) (Nat.cast_nonneg _)
  have ac (v : X × Z) (h : taskIndependentLaw P v = 0) : P v = 0 := by
    have hv : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hz : centerMarginal P v.2 = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hv
    exact le_antisymm
      (by simpa [hz] using (Finset.single_le_sum
        (fun x _ => hP (x,v.2)) (Finset.mem_univ v.1) :
        P v ≤ centerMarginal P v.2)) (hP v)
  have h := Finset.sum_le_sum fun v (_ : v ∈ univ) =>
    Nightfall.GEv6.Extraction.gibbs_term (hP v) (hQ v) (ac v)
  rw [Finset.sum_sub_distrib, ht, task_independent_total P ht, sub_self] at h
  exact h

/-- Universal lower bound with failures; no spatial restriction on the
center type and no premise that its law is uniform. -/
theorem calibrated_task_generation_lower (S : Z → Finset X) (m : ℕ)
    (hm : ∀ z, (S z).card ≤ m) (hmX : m ≤ Fintype.card X) (hm0 : 0 < m)
    (P : X × Z → ℝ) (hP : ∀ v, 0 ≤ P v) (ht : ∑ v, P v = 1)
    (a : ℝ) (ha : a ≤ eventMass (fun v : X × Z => decide (v.1 ∈ S v.2)) true P) :
    let p : ℝ := (m : ℝ) / Fintype.card X
    binaryKL (max p a) p ≤ Nightfall.GEv6.Extraction.klDiv P (taskIndependentLaw P) := by
  dsimp only
  let p : ℝ := (m : ℝ) / Fintype.card X
  have hN : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hp0 : 0 < p := div_pos (by exact_mod_cast hm0) hN
  have hp1 : p ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hmX)
  have ha1 : a ≤ 1 := by
    refine ha.trans ?_
    unfold eventMass
    rw [← ht]
    apply Finset.sum_le_sum
    intro v _
    unfold eventPart
    split <;> simp [hP]
  have hI := task_information_nonnegative P hP ht
  by_cases hOne : p = 1
  · change binaryKL (max p a) p ≤ _
    rw [hOne,max_eq_left ha1]
    simpa [binaryKL,bernoulliKLSplit] using hI
  have hplt : p < 1 := lt_of_le_of_ne hp1 hOne
  by_cases hap : a ≤ p
  · change binaryKL (max p a) p ≤ _
    rw [max_eq_left hap]
    simpa [binaryKL,bernoulliKLSplit] using hI
  obtain ⟨T,hST,hT⟩ := pad_task_slices S m hm hmX
  let c : X × Z → Bool := fun v => decide (v.1 ∈ T v.2)
  let Q := taskIndependentLaw P
  have hQ (v : X × Z) : 0 ≤ Q v :=
    div_nonneg (Finset.sum_nonneg (fun x _ => hP _)) (Nat.cast_nonneg _)
  have ac (v : X × Z) (h : Q v = 0) : P v = 0 := by
    have hz : centerMarginal P v.2 = 0 := (div_eq_zero_iff.mp h).resolve_right hN.ne'
    have hle : P v ≤ centerMarginal P v.2 :=
      Finset.single_le_sum (fun x _ => hP (x,v.2)) (Finset.mem_univ v.1)
    exact le_antisymm (hz ▸ hle) (hP v)
  have hc : eventMass c true Q = p :=
    uniform_independent_event_mass T m hT (centerMarginal P)
      (by unfold centerMarginal; rw [Fintype.sum_prod_type, Finset.sum_comm] at ht; exact ht)
  have hD := binary_event_kl_le c P Q hP hQ ac ht (task_independent_total P ht)
  rw [hc] at hD
  have hA : a ≤ eventMass c true P := ha.trans (padded_event_mass_ge S T hST P hP)
  have hCap : eventMass c true P ≤ 1 := by
    unfold eventMass
    rw [← ht]
    apply Finset.sum_le_sum
    intro v _
    unfold eventPart
    split <;> simp [hP]
  have hmono := binary_kl_mono_success p hp0 hplt
    ⟨(lt_of_not_ge hap).le,ha1⟩ ⟨(lt_of_not_ge hap).le.trans hA,hCap⟩ hA
  change binaryKL (max p a) p ≤ _
  rw [max_eq_right (lt_of_not_ge hap).le]
  exact hmono.trans hD

end
end Nightfall.GEv6.TaskPricing
