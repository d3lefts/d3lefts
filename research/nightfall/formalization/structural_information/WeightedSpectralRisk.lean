import AdaptiveSpectralRestorationSimulation
import WeightedSpectralRepair
import WeightedSpectralPatterns

/-! Weighted cylinder risk: actual residual dual, actual Fourier coefficients,
and arbitrary invariant probability masses. No weighted-risk hypothesis. -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_pair_amgm (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    |x| * |y| ≤ (u*x^2*(1/v)+v*y^2*(1/u))/2 := by
  have h1 : (u*x^2*(1/v))*(u*v)=u^2*x^2 := by
    field_simp [ne_of_gt hv]
    <;> ring
  have h2 : (v*y^2*(1/u))*(u*v)=v^2*y^2 := by
    field_simp [ne_of_gt hu]
    <;> ring
  have hs : 0 ≤ (u* |x|-v* |y|)^2 := sq_nonneg _
  have h3 : (u* |x|)^2=u^2*x^2 := by rw [mul_pow,sq_abs]
  have h4 : (v* |y|)^2=v^2*y^2 := by rw [mul_pow,sq_abs]
  have h5 : 2*(u*v)*(|x| * |y|) ≤ u^2*x^2+v^2*y^2 := by
    nlinarith only [hs,h3,h4]
  apply (mul_le_mul_right₀ (mul_pos hu hv)).mp
  calc
    |x| * |y| * (u*v) ≤ (u^2*x^2+v^2*y^2)/2 := by linarith
    _ = _ := by linarith only [h1,h2,show
      (u*x^2*(1/v)+v*y^2*(1/u))/2*(u*v) =
        ((u*x^2*(1/v))*(u*v)+(v*y^2*(1/u))*(u*v))/2 by ring]

theorem gram_weighted_row_cap {J : Type*} [DecidableEq J]
    (F : Finset J) (R : J → J → Prop) [DecidableRel R]
    (a w : J → ℝ) (G : J → J → ℝ) (mass cap : ℝ)
    (hmass : 0 ≤ mass)
    (hw : ∀ i ∈ F,0 < w i)
    (hsym : ∀ i j, R i j ↔ R j i)
    (hrow : ∀ i ∈ F,∑ j ∈ F.filter (R i),1/w j ≤ cap)
    (habs : ∀ i ∈ F,∀ j ∈ F,|G i j| ≤ mass)
    (hzero : ∀ i ∈ F,∀ j ∈ F,¬R i j → G i j=0) :
    (∑ i ∈ F,∑ j ∈ F,a i*a j*G i j) ≤ 
      mass*cap*(∑ i ∈ F,w i*(a i)^2) := by
  classical
  let E : J → ℝ := fun i => w i*(a i)^2
  have hterm (i j : J) (hi : i ∈ F) (hj : j ∈ F) :
      a i*a j*G i j ≤ if R i j then mass*(E i*(1/w j)+E j*(1/w i))/2 else 0 := by
    by_cases hr : R i j
    · rw [if_pos hr]
      have hh := weighted_pair_amgm (a i) (a j) (w i) (w j) (hw i hi) (hw j hj)
      calc
        _ ≤ |a i*a j*G i j| := le_abs_self _
        _ = |a i| * |a j| * |G i j| := by rw [abs_mul,abs_mul]
        _ ≤ |a i| * |a j| * mass := mul_le_mul_of_nonneg_left (habs i hi j hj) (by positivity)
        _ ≤ _ := by
          dsimp [E]
          nlinarith only [mul_le_mul_of_nonneg_right hh hmass]
    · rw [if_neg hr,hzero i hi j hj hr,mul_zero]
  have hsum := Finset.sum_le_sum (fun i hi =>
    Finset.sum_le_sum (fun j hj => hterm i j hi hj))
  have hA : (∑ i ∈ F,∑ j ∈ F,if R i j then E i*(1/w j) else 0)
 ≤ cap*(∑ i ∈ F,E i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_filter,← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg (hw i hi).le (sq_nonneg (a i)))
    simpa [E,mul_comm] using hh
  have hB : (∑ i ∈ F,∑ j ∈ F,if R i j then E j*(1/w i) else 0) =
      ∑ i ∈ F,∑ j ∈ F,if R i j then E i*(1/w j) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hh : R i j
    · simp [hh,(hsym i j).mp hh]
    · have hn : ¬ R j i := fun h => hh ((hsym j i).mp h)
      simp [hh,hn]
  have heq : (∑ i ∈ F,∑ j ∈ F,if R i j then mass*(E i*(1/w j)+E j*(1/w i))/2 else 0) =
      mass/2*((∑ i ∈ F,∑ j ∈ F,if R i j then E i*(1/w j) else 0)+
        (∑ i ∈ F,∑ j ∈ F,if R i j then E j*(1/w i) else 0)) := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j <;> simp [h] <;> ring
  rw [heq,hB] at hsum
  have h := mul_le_mul_of_nonneg_left hA hmass
  change _ ≤ mass*cap*(∑ i ∈ F,E i)
  nlinarith only [hsum,h]

theorem indicator_pair_weight (D : Submodule K (Word ι)) (A : Finset ι)
    (d m : ℕ) (hc : Clean D A d m) (S T : Finset ι)
    (hne : S ≠ T) (hr : indicator S-indicator T ∈ residual D A) :
    2*d-1 ≤ S.card+T.card := by
  have hsub : support (indicator S-indicator T) ⊆ S∪T := by
    intro i hi
    by_contra hn
    have hs : i ∉ S := fun hs => hn (Finset.mem_union_left _ hs)
    have ht : i ∉ T := fun ht => hn (Finset.mem_union_right _ ht)
    exact (mem_support _ _).mp hi (by simp [indicator,hs,ht])
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le S T)
  have hnon : indicator S-indicator T ≠ 0 := fun he =>
    hne (indicator_injective (sub_eq_zero.mp he))
  have hh := hc.1 _ hr hnon
  omega

theorem mixed_triple_forbidden (D : Submodule K (Word ι)) (A : Finset ι)
    (d m : ℕ) (hc : WeightedClean D A d m)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ d ∧ Disjoint A S)
    (hrel : ∀ S ∈ F,∀ T ∈ F,indicator S-indicator T ∈ residual D A)
    (hm : 3 ≤ F.card) (S0 : Finset ι) (h0 : S0 ∈ F) (hw0 : S0.card=d-1) : False := by
  classical
  have hh : 2 ≤ (F.erase S0).card := by
    rw [Finset.card_erase_of_mem h0]
    omega
  obtain ⟨H,hH,hcard⟩ := Finset.exists_subset_card_eq hh
  let e := Finset.equivFinOfCardEq hcard
  let S : Fin 2 → Finset ι := fun j => (e.symm j).1
  have hmem (j : Fin 2) : S j ∈ F.erase S0 := hH (e.symm j).2
  have hmemF (j : Fin 2) : S j ∈ F := Finset.mem_of_mem_erase (hmem j)
  have hinj : Function.Injective S := by
    intro j k h
    exact e.symm.injective (Subtype.ext h)
  apply hc.2
  refine ⟨S0,S,hw0,?_,fun j => (hF _ (hmemF j)).2,hinj,fun j => hrel _ (hmemF j) _ h0⟩
  intro j
  have h := indicator_pair_weight D A d m hc.1 (S j) S0
    (Finset.ne_of_mem_erase (hmem j)) (hrel _ (hmemF j) _ h0)
  have hle := (hF _ (hmemF j)).1
  omega

noncomputable def riskCap (d : ℕ) : ℝ := if d=2 then 2 else 1

theorem riskCap_nonneg (d : ℕ) : 0 ≤ riskCap d := by
  unfold riskCap
  split_ifs <;> norm_num

theorem weighted_fiber_cap (D : Submodule K (Word ι)) (A : Finset ι)
    (d m : ℕ) (hd : 2 ≤ d) (hmcap : m ≤ if d=2 then 4 else 3)
    (hc : WeightedClean D A d m)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ d ∧ Disjoint A S)
    (hne : ∀ S ∈ F,S.Nonempty) (S0 : Finset ι) (h0 : S0 ∈ F) :
    (∑ S ∈ F.filter (fun S => indicator S-indicator S0 ∈ residual D A),1/(S.card:ℝ))
 ≤ riskCap d := by
  classical
  let H := F.filter (fun S => indicator S-indicator S0 ∈ residual D A)
  have hcard : H.card ≤ m := clean_fiber_card D A d m hc.1 F hF S0 h0
  have hH (S : Finset ι) (hS : S ∈ H) : S.card ≤ d ∧ Disjoint A S :=
    hF S (Finset.mem_filter.mp hS).1
  have hrel (S : Finset ι) (hS : S ∈ H) (T : Finset ι) (hT : T ∈ H) :
      indicator S-indicator T ∈ residual D A := by
    have hh := (residual D A).sub_mem (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2
    convert hh using 1
    abel
  have hpair (S : Finset ι) (hS : S ∈ H) (T : Finset ι) (hT : T ∈ H) (hn : S ≠ T) :
      2*d-1 ≤ S.card+T.card := indicator_pair_weight D A d m hc.1 S T hn (hrel S hS T hT)
  have hpos (S : Finset ι) (hS : S ∈ H) : 1 ≤ S.card :=
    Finset.card_pos.mpr (hne S (Finset.mem_filter.mp hS).1)
  change (∑ S ∈ H,1/(S.card:ℝ)) ≤ riskCap d
  by_cases h2 : d=2
  · subst d
    simp only [riskCap,if_pos rfl] at *
    apply Nightfall.WeightedRestoration.quadratic_fiber_cap H Finset.card
      (hcard.trans hmcap) hpos (fun S hs => (hH S hs).1) (by simpa using hpair)
    rintro ⟨h4,S,hS,hs⟩
    exact mixed_triple_forbidden D A 2 m hc H hH hrel (by omega) S hS (by simpa using hs)
  · have hm3 : m ≤ 3 := by simpa [h2] using hmcap
    rw [riskCap,if_neg h2]
    by_cases h3 : d=3
    · subst d
      apply Nightfall.WeightedRestoration.cubic_fiber_cap H Finset.card
        (hcard.trans hm3) hpos (fun S hs => (hH S hs).1) (by simpa using hpair)
      rintro ⟨h4,S,hS,hs⟩
      exact mixed_triple_forbidden D A 3 m hc H hH hrel (by omega) S hS (by simpa using hs)
    · exact Nightfall.WeightedRestoration.high_fiber_cap H Finset.card d (by omega)
        (hcard.trans hm3) hpos (fun S hs => (hH S hs).1) hpair

theorem cylinder_weighted_spectral_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hd : 2 ≤ d)
    (hmcap : m ≤ if d=2 then 4 else 3) (hc : WeightedClean D A d m)
    (F : Finset (Finset ι)) (hF : ∀ S ∈ F,S.card ≤ d ∧ Disjoint A S)
    (hne : ∀ S ∈ F,S.Nonempty) (a : Finset ι → ℝ) :
    (∑ x,cylinderMass p A h x*(∑ S ∈ F,a S*character (indicator S) x)^2)
 ≤ (∑ x,cylinderMass p A h x)*riskCap d*(∑ S ∈ F,(S.card:ℝ)*(a S)^2) := by
  classical
  let p' := cylinderMass p A h
  have hp' : ∀ x,0 ≤ p' x := by
    intro x
    unfold p' cylinderMass
    split_ifs <;> simp [hp0 x]
  let R : Finset ι → Finset ι → Prop := fun S T => indicator T-indicator S ∈ residual D A
  let G : Finset ι → Finset ι → ℝ := fun S T => gram p' (indicator S) (indicator T)
  have hsym (S T : Finset ι) : R S T ↔ R T S := by
    change indicator T-indicator S ∈ residual D A ↔ indicator S-indicator T ∈ residual D A
    constructor <;> intro hh <;> simpa [neg_sub] using (residual D A).neg_mem hh
  have hrow (S : Finset ι) (hS : S ∈ F) :
      (∑ T ∈ F.filter (R S),1/(T.card:ℝ)) ≤ riskCap d :=
    weighted_fiber_cap D A d m hd hmcap hc F hF hne S hS
  have hzero (S : Finset ι) (hS : S ∈ F) (T : Finset ι) (hT : T ∈ F) (hn : ¬R S T) :
      G S T=0 := by
    exact cylinder_gram_zero D p hp A h S T (hF S hS).2 (hF T hT).2
      (fun he => hn ((hsym T S).mp he))
  rw [gram_expand]
  exact gram_weighted_row_cap F R a (fun S => (S.card:ℝ)) G (∑ x,p' x) (riskCap d)
    (Finset.sum_nonneg fun x _ => hp' x)
    (fun S hS => by exact_mod_cast (Finset.card_pos.mpr (hne S hS)))
    hsym hrow (fun S _ T _ => gram_abs p' hp' (indicator S) (indicator T)) hzero

theorem cylinder_weighted_coeff_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hd : 2 ≤ d)
    (hmcap : m ≤ if d=2 then 4 else 3) (hc : WeightedClean D A d m)
    (a : Coeff ι) (hdeg : degreeLE a d) (hu : unreadCoeffs a A) :
    (∑ x,cylinderMass p A h x*(poly a x-a ∅)^2)
 ≤ (∑ x,cylinderMass p A h x)*riskCap d*(∑ i,influence a i) := by
  classical
  let F : Finset (Finset ι) := univ.erase ∅
  have hn (S : Finset ι) (hS : S ∈ active a F) : S.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase (active_subset a F hS))
  have hb := cylinder_weighted_spectral_loss D p hp0 hp A h d m hd hmcap hc
    (active a F) (active_support a A d hdeg hu F) hn a
  simp only [active_sum] at hb
  rw [total_influence]
  have hmass : 0 ≤ ∑ x,cylinderMass p A h x := by
    apply Finset.sum_nonneg
    intro x _
    unfold cylinderMass
    split_ifs <;> simp [hp0 x]
  apply (show _ ≤ (∑ x,cylinderMass p A h x)*riskCap d*
      (∑ S ∈ active a F,(S.card:ℝ)*(a S)^2) from by simpa only [F,poly_centered] using hb).trans
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ _
    · intro S _ _
      positivity
  · exact mul_nonneg hmass (riskCap_nonneg d)

theorem cylinder_weighted_raw_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (a : Coeff ι) (d m : ℕ) (hd : 2 ≤ d)
    (hmcap : m ≤ if d=2 then 4 else 3) (hdeg : degreeLE a d) (h : History ι)
    (hc : WeightedClean D h.1 d m) :
    (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2)
 ≤ (∑ x,cylinderMass p h.1 h.2 x)*riskCap d*historyPhi a h := by
  classical
  have hl := cylinder_weighted_coeff_loss D p hp0 hp h.1 h.2 d m hd hmcap hc
    (historyCoeff a h) (restrict_degree a h.1 h.2 d hdeg) (restrict_unread a h.1 h.2)
  have he : (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) =
      ∑ x,cylinderMass p h.1 h.2 x*(poly (historyCoeff a h) x-historyCoeff a h ∅)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : ∀ j ∈ h.1,x j=h.2 j
    · simp only [historyOutput,historyCoeff,restrict_poly,fixRead_of_match _ _ _ hh]
    · simp [cylinderMass,hh]
  rw [he]
  exact hl

#print axioms weighted_pair_amgm
#print axioms gram_weighted_row_cap
#print axioms weighted_fiber_cap
#print axioms cylinder_weighted_spectral_loss
#print axioms cylinder_weighted_coeff_loss
#print axioms cylinder_weighted_raw_loss
end Nightfall.AdaptiveSpectralRestoration
