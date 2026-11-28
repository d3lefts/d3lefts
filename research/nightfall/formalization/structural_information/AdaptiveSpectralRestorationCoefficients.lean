import AdaptiveSpectralRestorationSpectral

/-! Actual multilinear coefficient model and conditional restriction.
All functions live on the original binary cube; coefficients of a read
coordinate vanish after restriction. -/
set_option maxHeartbeats 5000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Coeff (ι : Type*) := Finset ι → ℝ

noncomputable def poly (a : Coeff ι) (x : Word ι) : ℝ :=
  ∑ S : Finset ι,a S*character (indicator S) x

def degreeLE (a : Coeff ι) (d : ℕ) : Prop :=
  ∀ S, d < S.card → a S=0

def unreadCoeffs (a : Coeff ι) (A : Finset ι) : Prop :=
  ∀ S, ¬ Disjoint A S → a S=0

def fixRead (A : Finset ι) (h x : Word ι) : Word ι :=
  fun i => if i ∈ A then h i else x i

theorem fixRead_of_match (A : Finset ι) (h x : Word ι)
    (hm : ∀ i ∈ A, x i=h i) : fixRead A h x=x := by
  ext i
  by_cases hi : i ∈ A
  · simp [fixRead,hi,hm i hi]
  · simp [fixRead,hi]

theorem char_split (A S : Finset ι) (h x : Word ι) :
    character (indicator S) (fixRead A h x) =
      character (indicator (S∩A)) h*character (indicator (S\A)) x := by
  have he : dot (indicator S) (fixRead A h x) =
      dot (indicator (S∩A)) h+dot (indicator (S\A)) x := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : i ∈ S <;> by_cases ha : i ∈ A <;>
      simp [indicator,fixRead,hs,ha]
  simp only [character,he,signK_add]

noncomputable def restrictCoeff (a : Coeff ι) (A : Finset ι) (h : Word ι)
    (T : Finset ι) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S\A=T),
    a S*character (indicator (S∩A)) h

theorem restrict_poly (a : Coeff ι) (A : Finset ι) (h x : Word ι) :
    poly (restrictCoeff a A h) x = poly a (fixRead A h x) := by
  classical
  unfold poly restrictCoeff
  have hf := Finset.sum_fiberwise_eq_sum_filter
    (univ : Finset (Finset ι)) (univ : Finset (Finset ι))
    (fun S => S\A) (fun S => a S*character (indicator S) (fixRead A h x))
  simp only [Finset.mem_univ,Finset.filter_true] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := (Finset.mem_filter.mp hS).2
  rw [char_split,hs]
  ring

theorem restrict_degree (a : Coeff ι) (A : Finset ι) (h : Word ι) (d : ℕ)
    (hd : degreeLE a d) : degreeLE (restrictCoeff a A h) d := by
  classical
  intro T ht
  unfold restrictCoeff
  apply Finset.sum_eq_zero
  intro S hS
  have hs := (Finset.mem_filter.mp hS).2
  have hcard : T.card ≤ S.card := by
    rw [← hs]
    exact Finset.card_le_card Finset.sdiff_subset
  rw [hd S (lt_of_lt_of_le ht hcard),zero_mul]

theorem restrict_unread (a : Coeff ι) (A : Finset ι) (h : Word ι) :
    unreadCoeffs (restrictCoeff a A h) A := by
  classical
  intro T ht
  unfold restrictCoeff
  apply Finset.sum_eq_zero
  intro S hs
  have he := (Finset.mem_filter.mp hs).2
  exfalso
  apply ht
  rw [← he]
  apply Finset.disjoint_left.mpr
  intro i hi his
  exact (Finset.mem_sdiff.mp his).2 hi

noncomputable def energy (a : Coeff ι) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).erase ∅,(a S)^2

noncomputable def influence (a : Coeff ι) (i : ι) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => i ∈ S),(a S)^2

theorem energy_nonneg (a : Coeff ι) : 0 ≤ energy a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem influence_nonneg (a : Coeff ι) (i : ι) : 0 ≤ influence a i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem influence_read_zero (a : Coeff ι) (A : Finset ι)
    (ha : unreadCoeffs a A) (i : ι) (hi : i ∈ A) : influence a i=0 := by
  unfold influence
  apply Finset.sum_eq_zero
  intro S hS
  have hs := (Finset.mem_filter.mp hS).2
  have hn : ¬ Disjoint A S := fun hh => Finset.disjoint_left.mp hh hi hs
  simp [ha S hn]

theorem total_influence (a : Coeff ι) :
    ∑ i,influence a i = ∑ S : Finset ι,(S.card:ℝ)*(a S)^2 := by
  classical
  unfold influence
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp

theorem total_influence_bounds (a : Coeff ι) (d : ℕ)
    (hd : degreeLE a d) :
    energy a ≤ ∑ i,influence a i ∧ ∑ i,influence a i ≤ (d:ℝ)*energy a := by
  classical
  rw [total_influence]
  have he : (∑ S : Finset ι,(S.card:ℝ)*(a S)^2) =
      ∑ S ∈ (univ : Finset (Finset ι)).erase ∅,(S.card:ℝ)*(a S)^2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    simp
  rw [he]
  unfold energy
  constructor
  · apply Finset.sum_le_sum
    intro S hS
    have hpos : 0 < S.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    have hc : (1:ℝ) ≤ S.card := by exact_mod_cast hpos
    simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (a S))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    by_cases h : d < S.card
    · simp [hd S h]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_not_gt h))
        (sq_nonneg (a S))

theorem char_single_flip (S : Finset ι) (i : ι) :
    character (indicator S) (Pi.single i 1) = if i ∈ S then -1 else 1 := by
  classical
  have hd : dot (indicator S) (Pi.single i 1) = indicator S i := by
    unfold dot
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [character,hd]
  by_cases h : i ∈ S <;> simp [indicator,signK,h]

noncomputable def derivativeEnergy (a : Coeff ι) (i : ι) (x : Word ι) : ℝ :=
  ((poly a x-poly a (x+Pi.single i 1))/2)^2

theorem derivative_expansion (a : Coeff ι) (i : ι) (x : Word ι) :
    (poly a x-poly a (x+Pi.single i 1))/2 =
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => i ∈ S),
        a S*character (indicator S) x := by
  classical
  unfold poly
  rw [← Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [character_translate,char_single_flip]
  by_cases h : i ∈ S <;> simp [h] <;> ring

theorem fixRead_flip (A : Finset ι) (h x : Word ι) (i : ι) (hi : i ∉ A) :
    fixRead A h (x+Pi.single i 1)=fixRead A h x+Pi.single i 1 := by
  ext j
  by_cases hj : j ∈ A
  · have hji : j ≠ i := fun he => hi (he ▸ hj)
    simp [fixRead,hj,Pi.single_eq_of_ne hji]
  · simp [fixRead,hj]

theorem derivative_restrict (a : Coeff ι) (A : Finset ι) (h x : Word ι)
    (hm : ∀ i ∈ A,x i=h i) (i : ι) (hi : i ∉ A) :
    derivativeEnergy (restrictCoeff a A h) i x=derivativeEnergy a i x := by
  unfold derivativeEnergy
  rw [restrict_poly,restrict_poly,fixRead_flip A h x i hi,fixRead_of_match A h x hm]

/-- Product uniform mean of a multilinear coefficient table is its constant
coefficient; for the proof the constant leaf value is used directly. -/
theorem char_zero (x : Word ι) : character (indicator (∅ : Finset ι)) x=1 := by
  simp [character,indicator_empty,dot,signK]

theorem poly_centered (a : Coeff ι) (x : Word ι) :
    poly a x-a ∅ = ∑ S ∈ (univ : Finset (Finset ι)).erase ∅,
      a S*character (indicator S) x := by
  unfold poly
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι)),char_zero,mul_one]
  ring

#print axioms restrict_poly
#print axioms restrict_degree
#print axioms restrict_unread
#print axioms total_influence_bounds
#print axioms derivative_expansion
#print axioms derivative_restrict
#print axioms poly_centered
end Nightfall.AdaptiveSpectralRestoration
