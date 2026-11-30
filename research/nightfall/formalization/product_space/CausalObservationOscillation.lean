import PaperVILinearCharge

/-!
Causal Observation v1.0 — actual finite product oscillation mechanism.
New proof candidates against the existing Route1/PaperVI source model.
No degree assumption in the contrast or private variance estimates.
The sharp Pinsker coefficient and mixed-profile tree terminal are separate
obligations; this file is not the complete manuscript certificate.
-/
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

/-- Actual coordinatewise oscillation upper bounds on the full product. -/
def Envelope (g : (ι → α) → ℝ) (D : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∀ i x a, |g x - g (Function.update x i a)| ≤ D i

/-- Restrictions preserve all surviving oscillations and eliminate the paid one. -/
theorem envelope_section (g : (ι → α) → ℝ) (D : ι → ℝ)
    (hD : Envelope g D) (j : ι) (b : α) :
    Envelope (sect g j b) (fun i => if i = j then 0 else D i) := by
  classical
  refine ⟨fun i => by split_ifs <;> first | exact le_rfl | exact hD.1 i, ?_⟩
  intro i x a
  by_cases hi : i = j
  · subst i
    simp [sect, Function.update_idem]
  · simp only [hi, if_false, sect]
    rw [Function.update_comm hi]
    exact hD.2 i (Function.update x j b) a

/-- Change only a specified set of coordinates; no global-degree premise. -/
theorem envelope_on_set (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D)
    (S : Finset ι) (x y : ι → α) (hxy : ∀ i, i ∉ S → x i = y i) :
    |g x - g y| ≤ ∑ i ∈ S, D i := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
      have he : x = y := funext fun i => hxy i (Finset.notMem_empty i)
      simp [he]
  | insert j S hj ih =>
      let z := Function.update x j (y j)
      have hz : ∀ i, i ∉ S → z i = y i := by
        intro i hi
        by_cases he : i = j
        · subst i
          simp [z]
        · rw [show z i = x i from Function.update_of_ne he _ _]
          exact hxy i (fun hm => (Finset.mem_insert.mp hm).elim he hi)
      have h1 : |g x - g z| ≤ D j := hD.2 j x (y j)
      have h2 := ih z hz
      rw [Finset.sum_insert hj]
      calc
        |g x - g y| = |(g x-g z)+(g z-g y)| := by congr 1; ring
        _ ≤ |g x-g z|+|g z-g y| := abs_add_le _ _
        _ ≤ D j + ∑ i ∈ S, D i := add_le_add h1 h2

theorem envelope_difference (g : (ι → α) → ℝ) (D : ι → ℝ)
    (hD : Envelope g D) (x y : ι → α) :
    |g x - g y| ≤ ∑ i, if x i ≠ y i then D i else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply envelope_on_set g D hD
  intro i hi
  by_contra hn
  exact hi (by simp [hn])

/-- Weighted Cauchy–Schwarz, including the zero-envelope case. -/
theorem weighted_contrast_square (D T : ι → ℝ) (hD : ∀ i, 0 ≤ D i) :
    (∑ i, D i*T i)^2 ≤ (∑ i, D i)*(∑ i, D i*T i^2) := by
  classical
  let A : ℝ := ∑ i, D i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => hD i
  rcases hA0.eq_or_lt with hz | hp
  · have he : ∀ i, D i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hD i)).mp hz.symm i (mem_univ i)
    simp [he]
  · let p : ι → ℝ := fun i => D i / A
    have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (hD i) hp.le
    have hp1 : ∑ i, p i = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self hp.ne'
    have hj := weighted_square_jensen p hp0 hp1 T
    have h1 : (∑ i, p i*T i) = (∑ i, D i*T i)/A := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    have h2 : (∑ i, p i*T i^2) = (∑ i, D i*T i^2)/A := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    rw [h1,h2,div_pow,div_le_iff₀ (sq_pos_of_pos hp)] at hj
    have he : (∑ i, D i*T i^2)/A*A^2 = A*(∑ i, D i*T i^2) := by
      field_simp [hp.ne'] <;> ring
    rw [he] at hj
    exact hj

/-- Marginal-by-marginal product-mean contrast on the existing maximal
star seed. The common reference expectation is independent of the label;
it does not require a new probabilistic representation or a paid seed query. -/
theorem seed_mean_contrast
    (P : Θ → ι → α → ℝ) (q : ι → α → ℝ)
    (κ : ι → Seed α Θ → ℝ) (hκ : SeedCoupling P q κ)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D) (θ : Θ) :
    |pexp (P θ) g - ∑ u, seedMass κ u * g (refOf u)| ≤
      ∑ i, D i*tvd (P θ i) (q i) := by
  classical
  have hs (i : ι) :
      (∑ u : ι → Seed α Θ, seedMass κ u *
        (if (u i).2 θ ≠ (u i).1 then D i else 0)) ≤ D i*tvd (P θ i) (q i) := by
    have hm := hκ.mis i θ
    have he := sum_prodMass_coord κ hκ.total i
      (fun v : Seed α Θ => if v.2 θ ≠ v.1 then D i else 0)
    change (∑ u : ι → Seed α Θ, seedMass κ u *
      (if (u i).2 θ ≠ (u i).1 then D i else 0)) = _ at he
    rw [he]
    have he' : (∑ v : Seed α Θ, κ i v *
        (if v.2 θ ≠ v.1 then D i else 0)) =
        D i * ∑ v ∈ univ.filter (fun v : Seed α Θ => v.2 θ ≠ v.1), κ i v := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [he']
    exact mul_le_mul_of_nonneg_left hm (hD.1 i)
  rw [← seed_comp_pexp P q κ hκ θ g, ← Finset.sum_sub_distrib]
  calc
    |∑ u : ι → Seed α Θ, (seedMass κ u*g (compOf θ u) -
       seedMass κ u*g (refOf u))| ≤
        ∑ u : ι → Seed α Θ, |seedMass κ u*g (compOf θ u) -
          seedMass κ u*g (refOf u)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : ι → Seed α Θ, seedMass κ u *
          ∑ i, if (u i).2 θ ≠ (u i).1 then D i else 0 := by
        apply Finset.sum_le_sum
        intro u _
        rw [← mul_sub, abs_mul, abs_of_nonneg (seedMass_nonneg κ hκ.nonneg u)]
        exact mul_le_mul_of_nonneg_left
          (envelope_difference g D hD (compOf θ u) (refOf u))
          (seedMass_nonneg κ hκ.nonneg u)
    _ = ∑ i, ∑ u : ι → Seed α Θ, seedMass κ u *
          (if (u i).2 θ ≠ (u i).1 then D i else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ i, D i*tvd (P θ i) (q i) := Finset.sum_le_sum fun i _ => hs i

/-- Latent component-mean variance bounded by the actual squared marginal
TV costs. This is the new source-level inequality in Lemma 3.1. -/
theorem latent_variance_tv
    (P : Θ → ι → α → ℝ) (q : ι → α → ℝ)
    (κ : ι → Seed α Θ → ℝ) (hκ : SeedCoupling P q κ)
    (π : Θ → ℝ) (hπ0 : ∀ θ, 0 ≤ π θ) (hπ1 : ∑ θ, π θ = 1)
    (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D) :
    (∑ θ, π θ*(pexp (P θ) g - ∑ a, π a*pexp (P a) g)^2) ≤
      (∑ i, D i) * ∑ i, D i*(∑ θ, π θ*tvd (P θ i) (q i)^2) := by
  classical
  let r : ℝ := ∑ u, seedMass κ u*g (refOf u)
  let A : ℝ := ∑ i, D i
  have hcenter := weighted_centered_square_identity π hπ1 (fun θ => pexp (P θ) g) r
  have hvar : (∑ θ, π θ*(pexp (P θ) g - ∑ a, π a*pexp (P a) g)^2) ≤
      ∑ θ, π θ*(pexp (P θ) g-r)^2 := by linarith [sq_nonneg ((∑ a, π a*pexp (P a) g)-r)]
  refine hvar.trans ?_
  calc
    (∑ θ, π θ*(pexp (P θ) g-r)^2) ≤
        ∑ θ, π θ*(A*∑ i, D i*tvd (P θ i) (q i)^2) := by
      apply Finset.sum_le_sum
      intro θ _
      apply mul_le_mul_of_nonneg_left _ (hπ0 θ)
      have hc := seed_mean_contrast P q κ hκ g D hD θ
      have hsq : (pexp (P θ) g-r)^2 ≤ (∑ i, D i*tvd (P θ i) (q i))^2 := by
        rw [← sq_abs (pexp (P θ) g-r)]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      exact hsq.trans (weighted_contrast_square D (fun i => tvd (P θ i) (q i)) hD.1)
    _ = A * ∑ i, D i*(∑ θ, π θ*tvd (P θ i) (q i)^2) := by
      calc
        _ = ∑ θ, ∑ i, A*D i*(π θ*tvd (P θ i) (q i)^2) := by
          apply Finset.sum_congr rfl
          intro θ _
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ∑ i, ∑ θ, A*D i*(π θ*tvd (P θ i) (q i)^2) := Finset.sum_comm
        _ = _ := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro θ _
          ring

/-- Quantitative selection from the private and latent variance bounds.
The factor 2 here is the sharp Pinsker normalization in the paper. -/
theorem guarded_gain {A τ w z : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (D I : ι → ℝ) (hD : ∀ i, 0 ≤ D i) (hI : ∀ i, 0 ≤ I i)
    (hcap : ∑ i, D i ≤ A)
    (hpriv : w ≤ τ/2)
    (hlat : z ≤ (∑ i, D i)/2 * ∑ i, D i*I i)
    (hrisk : τ < w+z) :
    ∃ i, τ/A^2 < I i := by
  classical
  by_contra! h
  have hsum : (∑ i, D i*I i) ≤ (∑ i, D i)*(τ/A^2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hD i)
  have hDsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  have hbound := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (∑ i, D i)/2 by positivity)
  have hsquare : (∑ i, D i)^2 ≤ A^2 := pow_le_pow_left₀ hDsum hcap 2
  have hscale := mul_le_mul_of_nonneg_right hsquare (show 0 ≤ τ/A^2 by positivity)
  have he : A^2*(τ/A^2) = τ := by field_simp
  nlinarith only [hpriv,hlat,hrisk,hbound,hscale,he]

#print axioms Nightfall.CausalObservation.envelope_section
#print axioms Nightfall.CausalObservation.envelope_on_set
#print axioms Nightfall.CausalObservation.envelope_difference
#print axioms Nightfall.CausalObservation.weighted_contrast_square
#print axioms Nightfall.CausalObservation.seed_mean_contrast
#print axioms Nightfall.CausalObservation.latent_variance_tv
#print axioms Nightfall.CausalObservation.guarded_gain

end Nightfall.CausalObservation
