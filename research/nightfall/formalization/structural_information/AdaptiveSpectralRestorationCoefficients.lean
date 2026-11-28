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

/-- Remove identically zero coefficients, without changing any expansion. -/
noncomputable def active (a : Coeff ι) (F : Finset (Finset ι)) : Finset (Finset ι) :=
  F.filter (fun S => a S ≠ 0)

theorem active_subset (a : Coeff ι) (F : Finset (Finset ι)) : active a F ⊆ F :=
  Finset.filter_subset _ _

theorem active_sum (a : Coeff ι) (F : Finset (Finset ι)) (b : Finset ι → ℝ) :
    ∑ S ∈ active a F,a S*b S = ∑ S ∈ F,a S*b S := by
  classical
  apply Finset.sum_subset (active_subset a F)
  intro S hS hn
  have hz : a S=0 := by
    by_contra hh
    exact hn (Finset.mem_filter.mpr ⟨hS,hh⟩)
  simp [hz]

theorem active_energy (a : Coeff ι) (F : Finset (Finset ι)) :
    ∑ S ∈ active a F,(a S)^2 = ∑ S ∈ F,(a S)^2 := by
  simpa [pow_two] using active_sum a F a

theorem active_support (a : Coeff ι) (A : Finset ι) (d : ℕ)
    (hd : degreeLE a d) (hu : unreadCoeffs a A) (F : Finset (Finset ι)) :
    ∀ S ∈ active a F,S.card ≤ d ∧ Disjoint A S := by
  classical
  intro S hS
  have hn := (Finset.mem_filter.mp hS).2
  exact ⟨le_of_not_gt (fun h => hn (hd S h)),by
    by_contra h; exact hn (hu S h)⟩

theorem cylinder_coeff_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hc : Clean D A d m)
    (a : Coeff ι) (hd : degreeLE a d) (hu : unreadCoeffs a A) :
    (∑ x,cylinderMass p A h x*(poly a x-a ∅)^2)
      ≤ (∑ x,cylinderMass p A h x)*(m:ℝ)*energy a := by
  classical
  let F : Finset (Finset ι) := univ.erase ∅
  have hb := cylinder_spectral_loss D p hp0 hp A h d m hc (active a F)
    (active_support a A d hd hu F) a
  simp only [active_sum,active_energy] at hb
  exact (by simpa only [poly_centered,energy,F] using hb)

theorem shared_support_bound (S T : Finset ι) (i : ι) (hiS : i ∈ S) (hiT : i ∈ T)
    (d : ℕ) (hS : S.card ≤ d) (hT : T.card ≤ d) :
    (support (indicator S-indicator T)).card ≤ 2*d-2 := by
  classical
  have hsub : support (indicator S-indicator T) ⊆ S.erase i ∪ T.erase i := by
    intro j hj
    have hn := (mem_support _ _).1 hj
    by_cases hjs : j ∈ S <;> by_cases hjt : j ∈ T
    · exfalso; apply hn; simp [indicator,hjs,hjt]
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hjt (h.symm ▸ hiT),hjs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hjs (h.symm ▸ hiS),hjt⟩)
    · exfalso; apply hn; simp [indicator,hjs,hjt]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hiS,Finset.card_erase_of_mem hiT] at hcard
  have hspos := Finset.card_pos.mpr ⟨i,hiS⟩
  have htpos := Finset.card_pos.mpr ⟨i,hiT⟩
  omega

/-- Actual conditional derivative moment is exactly the product-cube
influence, because every pair of active derivative supports shares i. -/
theorem cylinder_derivative_eq (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hc : Clean D A d m)
    (a : Coeff ι) (hd : degreeLE a d) (hu : unreadCoeffs a A) (i : ι) :
    (∑ x,cylinderMass p A h x*derivativeEnergy a i x) =
      (∑ x,cylinderMass p A h x)*influence a i := by
  classical
  let F : Finset (Finset ι) := univ.filter (fun S => i ∈ S)
  have hF := active_support a A d hd hu F
  have hz (S : Finset ι) (hS : S ∈ active a F) (T : Finset ι)
      (hT : T ∈ active a F) (hne : S ≠ T) :
      gram (cylinderMass p A h) (indicator S) (indicator T)=0 := by
    apply cylinder_gram_zero D p hp A h S T (hF S hS).2 (hF T hT).2
    intro hr
    have hn : indicator S-indicator T ≠ 0 := fun he =>
      hne (indicator_injective (sub_eq_zero.mp he))
    have hsi : i ∈ S := (Finset.mem_filter.mp (active_subset a F hS)).2
    have hti : i ∈ T := (Finset.mem_filter.mp (active_subset a F hT)).2
    exact (not_lt_of_ge (shared_support_bound S T i hsi hti d (hF S hS).1 (hF T hT).1))
      (hc.1 _ hr hn)
  have he := gram_orthogonal_energy (cylinderMass p A h) (active a F) a hz
  simp only [active_sum,active_energy] at he
  simpa only [derivativeEnergy,derivative_expansion,influence,F] using he

noncomputable def uniformMass (ι : Type*) [Fintype ι] [DecidableEq ι] : Word ι → ℝ :=
  fun _ => 1/(Fintype.card (Word ι):ℝ)

theorem uniformMass_sum : ∑ x : Word ι, uniformMass ι x = 1 := by
  classical
  have hpos : (0:ℝ) < Fintype.card (Word ι) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (Word ι) from ⟨0⟩))
  simp only [uniformMass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [ne_of_gt hpos]

theorem uniformMass_inv (D : Submodule K (Word ι)) :
    invariantMass D (uniformMass ι) := fun _ _ _ => rfl

theorem uniform_gram_orthogonal (S T : Finset ι) (hne : S ≠ T) :
    gram (uniformMass ι) (indicator S) (indicator T)=0 := by
  classical
  have hn : indicator S-indicator T ∉ residual (⊥ : Submodule K (Word ι)) ∅ := by
    simp [residual,sub_eq_zero,indicator_injective.eq_iff,hne]
  have h := cylinder_gram_zero (⊥ : Submodule K (Word ι)) (uniformMass ι)
    (uniformMass_inv _) ∅ 0 S T (by simp) (by simp) hn
  have he : cylinderMass (uniformMass ι) ∅ 0 = uniformMass ι := by
    funext x
    simp [cylinderMass]
  rw [he] at h
  exact h

theorem uniform_parseval (a : Coeff ι) :
    ∑ x,uniformMass ι x*(poly a x)^2 = ∑ S : Finset ι,(a S)^2 := by
  have h := gram_orthogonal_energy (uniformMass ι) univ a
    (fun S _ T _ hn => uniform_gram_orthogonal S T hn)
  simpa [poly,uniformMass_sum] using h

theorem uniform_mean (a : Coeff ι) :
    ∑ x,uniformMass ι x*poly a x = a ∅ := by
  classical
  unfold poly
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single (∅ : Finset ι)]
  · simp only [char_zero,mul_one]
    rw [← Finset.sum_mul,uniformMass_sum,one_mul]
  · intro S _ hn
    have hz := uniform_gram_orthogonal S ∅ hn
    simp only [gram,char_zero,mul_one] at hz
    calc
      (∑ x,uniformMass ι x*(a S*character (indicator S) x)) =
          a S*∑ x,uniformMass ι x*character (indicator S) x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = 0 := by rw [hz,mul_zero]
  · simp

theorem uniform_energy_le (a : Coeff ι)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1) : energy a ≤ 1/4 := by
  have hh : (∑ x,uniformMass ι x*(poly a x)^2) ≤
      ∑ x,uniformMass ι x*poly a x := by
    apply Finset.sum_le_sum
    intro x _
    have h := mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)
    apply mul_le_mul_of_nonneg_left
    · nlinarith
    · unfold uniformMass; positivity
  rw [uniform_parseval,uniform_mean] at hh
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))] at hh
  change (a ∅)^2+energy a ≤ a ∅ at hh
  nlinarith [sq_nonneg (a ∅-1/2)]

theorem uniform_mean_range (a : Coeff ι)
    (hb : ∀ x,0 ≤ poly a x ∧ poly a x ≤ 1) : 0 ≤ a ∅ ∧ a ∅ ≤ 1 := by
  rw [← uniform_mean a]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (by unfold uniformMass; positivity) (hb x).1
  · rw [← uniformMass_sum (ι := ι)]
    apply Finset.sum_le_sum
    intro x _
    simpa using mul_le_mul_of_nonneg_left (hb x).2
      (by unfold uniformMass; positivity : 0 ≤ uniformMass ι x)

#print axioms cylinder_coeff_loss
#print axioms cylinder_derivative_eq
#print axioms uniform_parseval
#print axioms uniform_mean
#print axioms uniform_energy_le
#print axioms uniform_mean_range

end Nightfall.AdaptiveSpectralRestoration
