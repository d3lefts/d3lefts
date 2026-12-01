import CausalObservationOscillation

namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.QuadraticWynerLabelProjection
open Nightfall.QuadraticWynerQ2SourceBridge
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture
open Nightfall.Observability.ActualProductMergeTower (originalMass)
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualSourceVarianceEnergy
open Nightfall.Observability.ActualSourceInfluenceEnergy

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
variable {Θ : Type} [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

/-- Exact two-copy variance identity on an arbitrary finite alphabet. -/
theorem pair_variance_identity (p f : α → ℝ) (hp : ∑ a, p a = 1) (c : ℝ) :
    (∑ a, ∑ b, p a*p b*((f a-f b)^2/2)) =
      (∑ a, p a*(f a-c)^2) - (∑ a, p a*(f a-c))^2 := by
  classical
  let h : α → ℝ := fun a => f a-c
  have hf (a b : α) : p a*p b*((f a-f b)^2/2) =
      p a*p b*(h a)^2/2 + p a*p b*(h b)^2/2 -
        (p a*h a)*(p b*h b) := by dsimp [h]; ring
  simp_rw [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ a, ∑ b, p a*p b*(h a)^2/2) =
      (∑ a, p a*(h a)^2)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_div]
    congr 1
    calc
      (∑ b, p a*p b*(h a)^2) = (∑ b, p b)*(p a*(h a)^2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by rw [hp, one_mul]
  have h2 : (∑ a, ∑ b, p a*p b*(h b)^2/2) =
      (∑ a, p a*(h a)^2)/2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ a, ∑ b, p a*p b*(h a)^2/2 := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := h1
  have h3 : (∑ a, ∑ b, (p a*h a)*(p b*h b)) = (∑ a, p a*h a)^2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [h1,h2,h3]
  dsimp [h]
  ring

/-- Popoviciu's quarter-range bound, proved using the actual alphabet
and a midpoint, not an asserted variance cap. -/
theorem pair_variance_cap (p f : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ a b, |f a-f b| ≤ D) :
    (∑ a, ∑ b, p a*p b*((f a-f b)^2/2)) ≤ D^2/4 := by
  classical
  let S : Finset ℝ := univ.image f
  have hn : S.Nonempty := Finset.image_nonempty.mpr univ_nonempty
  let l := S.min' hn
  have hl : l ∈ S := Finset.min'_mem S hn
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hl
  have hlow (b : α) : l ≤ f b :=
    Finset.min'_le S _ (Finset.mem_image.mpr ⟨b,mem_univ b,rfl⟩)
  have hhigh (b : α) : f b ≤ l+D := by
    have hb := (abs_le.mp (hdiam b a)).2
    linarith
  let c := l+D/2
  have hc (b : α) : (f b-c)^2 ≤ D^2/4 := by
    have hab : |f b-c| ≤ D/2 := abs_le.mpr ⟨by dsimp [c]; linarith [hlow b],by dsimp [c]; linarith [hhigh b]⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  rw [pair_variance_identity p f hp1 c]
  have hsum : ∑ b, p b*(f b-c)^2 ≤ D^2/4 := by
    calc
      _ ≤ ∑ b, p b*(D^2/4) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hc b) (hp0 b)
      _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
  linarith [sq_nonneg (∑ b, p b*(f b-c))]

/-- The actual resampling influence is the conditional two-copy
variance, averaged over the remaining product. -/
theorem pinfl_envelope_cap (p : ι → α → ℝ) (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (g : (ι → α) → ℝ) (D : ι → ℝ)
    (hD : Envelope g D) (j : ι) :
    pinfl p g j ≤ D j^2/4 := by
  classical
  let F : (ι → α) → ℝ :=
    fun x => ∑ b, p j b*((g x-g (Function.update x j b))^2/2)
  have he : pinfl p g j = ∑ x, prodMass p x * F x := by
    unfold pinfl
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [F]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, ← resample_sum p hp1 j F]
  have hfactor (x : ι → α) :
      (∑ a, prodMass p x*p j a*F (Function.update x j a)) =
      prodMass p x*(∑ a, ∑ b, p j a*p j b*
        ((g (Function.update x j a)-g (Function.update x j b))^2/2)) := by
    simp only [F, Function.update_idem, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun b _ => by ring
  calc
    _ = ∑ x, prodMass p x*(∑ a, ∑ b, p j a*p j b*
        ((g (Function.update x j a)-g (Function.update x j b))^2/2)) :=
      Finset.sum_congr rfl fun x _ => hfactor x
    _ ≤ ∑ x, prodMass p x*(D j^2/4) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (prodMass_nonneg' p hp0 x)
      apply pair_variance_cap (p j) (fun b => g (Function.update x j b))
        (hp0 j) (hp1 j) (D j) (hD.1 j)
      intro a b
      simpa only [Function.update_idem] using hD.2 j (Function.update x j a) b
    _ = _ := by rw [← Finset.sum_mul,sum_prodMass p hp1,one_mul]

/-- Efron–Stein directly from the existing exact source ANOVA.
Unlike the degree cap this uses all interaction levels. -/
theorem efron_stein_actual (p : ι → α → ℝ) (hp0 : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (g : (ι → α) → ℝ) :
    pvar p g ≤ ∑ j, pinfl p g j := by
  classical
  let E : Finset ι → ℝ := fun S => ∑ x : ι → α, originalMass p x*(esComp p S g x)^2
  have hE0 (S : Finset ι) : 0 ≤ E S :=
    Finset.sum_nonneg fun x _ => mul_nonneg
      (show 0 ≤ originalMass p x from prodMass_nonneg' p hp0 x) (sq_nonneg _)
  have hi (i : ι) : pinfl p g i = ∑ S : Finset ι, if i ∈ S then E S else 0 := by
    rw [route1_influence_eq_q2_source p hp1 g i]
    exact original_source_influence_eq_interaction_energy p hp1 g i
  have hv : pvar p g = ∑ S : Finset ι, if S = ∅ then 0 else E S := by
    rw [route1_variance_eq_q2_source p g]
    exact actual_source_variance_es_energy p hp1 g
  have hcount (S : Finset ι) : (∑ i : ι, if i ∈ S then E S else 0) =
      (S.card : ℝ)*E S := by
    rw [← Finset.sum_filter]
    have he : (univ : Finset ι).filter (fun i => i ∈ S) = S := by ext i; simp
    rw [he]
    simp [nsmul_eq_mul]
  simp_rw [hi]
  rw [Finset.sum_comm,hv]
  simp_rw [hcount]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hs : S = ∅
  · subst S; simp
  · rw [if_neg hs]
    have hn : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hnR : (1 : ℝ) ≤ S.card := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right hnR (hE0 S)]

theorem private_variance_cap (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (π : Θ → ℝ) (hπ0 : ∀ θ, 0 ≤ π θ) (hπ1 : ∑ θ, π θ = 1)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D) :
    ∑ θ, π θ*pvar (P θ) g ≤ (∑ i, D i^2)/4 := by
  have hc (θ : Θ) : pvar (P θ) g ≤ (∑ i, D i^2)/4 := by
    refine (efron_stein_actual (P θ) (hP0 θ) (hP1 θ) g).trans ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => pinfl_envelope_cap (P θ) (hP0 θ) (hP1 θ) g D hD i
  calc
    _ ≤ ∑ θ, π θ*((∑ i, D i^2)/4) :=
      Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hc θ) (hπ0 θ)
    _ = _ := by rw [← Finset.sum_mul,hπ1,one_mul]

theorem light_private_cap (D : ι → ℝ) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hD : ∀ i, 0 ≤ D i) (hsum : ∑ i, D i ≤ A)
    (hlight : ∀ i, D i ≤ 2*τ/A) :
    (∑ i, D i^2)/4 ≤ τ/2 := by
  have hterm (i : ι) : D i^2 ≤ (2*τ/A)*D i := by
    nlinarith only [mul_le_mul_of_nonneg_right (hlight i) (hD i)]
  have hs : ∑ i, D i^2 ≤ (2*τ/A)*∑ i, D i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*τ/A by positivity)
  have he : 2*τ/A*A = 2*τ := by field_simp [hA.ne']
  linarith only [hs,h,he]

#print axioms Nightfall.CausalObservation.pair_variance_identity
#print axioms Nightfall.CausalObservation.pair_variance_cap
#print axioms Nightfall.CausalObservation.pinfl_envelope_cap
#print axioms Nightfall.CausalObservation.efron_stein_actual
#print axioms Nightfall.CausalObservation.private_variance_cap
#print axioms Nightfall.CausalObservation.light_private_cap
end Nightfall.CausalObservation
