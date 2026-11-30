import RobustSlices
import RobustEntropy

namespace Nightfall.TC21
open Finset Real
open Nightfall.TensorCharacterV12.RobustGeometry
open Nightfall.TensorCharacterV12.RobustList
open Nightfall.SynthesisWynerEntropy (Recovery)
open Nightfall.Route1FiniteEntropyProjection (H entropy_perspective)
open Nightfall.ProductSpace.Transfer (prodMass)
open Nightfall.Route1Polylog (wynerGen wynerCI wynerSet wynerCI_eq_wynerGen
  wynerSet_nonempty mutInfo_eq Hent prodMass_total)
set_option maxHeartbeats 40000000
noncomputable section

section Geometry
variable {I K A : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Nonempty A]

def goodWords (C : Finset (I → Bool)) (E : (K → A) → I → Bool)
    (R : (I → Bool) → K → A) (t : ℕ) (z : K → A) : Finset (I → Bool) :=
  C.filter (fun x => R x = z ∧ hd (E z) x ≤ t)

/-- A good coupling atom is valid, and outside the off-mode set its codeword
belongs to the actual heavy-coordinate recovery list. -/
theorem goodWords_subset_list (C : Finset (I → Bool)) (E : (K → A) → I → Bool)
    (R : (I → Bool) → K → A) (t : ℕ) (H : Finset K) (m z : K → A)
    (hz : z ∉ (validTuples C E R t).filter (fun y => ∃ i ∉ H,y i ≠ m i)) :
    goodWords C E R t z ⊆ codeList C E R H m t := by
  classical
  intro x hx
  obtain ⟨hxC,hr,he⟩ := Finset.mem_filter.mp hx
  have hv : z ∈ validTuples C E R t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hxC,hr,he⟩
  apply (list_mem C E R H m t x).mpr
  refine ⟨hxC,by rw [hr]; exact he,?_⟩
  intro i hi
  rw [hr]
  by_contra hn
  exact hz (Finset.mem_filter.mpr ⟨hv,i,hi,hn⟩)

theorem goodWords_mass_le_valid (C : Finset (I → Bool)) (E : (K → A) → I → Bool)
    (R : (I → Bool) → K → A) (t : ℕ)
    (k : (K → A) → (I → Bool) → ℝ) (hk : ∀ z x,0 ≤ k z x)
    (hk1 : ∀ z,∑ x,k z x=1) (z : K → A) :
    (∑ x ∈ goodWords C E R t z,k z x) ≤
      if z ∈ validTuples C E R t then 1 else 0 := by
  classical
  by_cases hv : z ∈ validTuples C E R t
  · rw [if_pos hv,← hk1 z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hk z x)
  · rw [if_neg hv]
    have he : goodWords C E R t z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxC,hr,he⟩ := Finset.mem_filter.mp hx
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hxC,hr,he⟩)
    simp [he]

theorem component_list_mass (C : Finset (I → Bool)) (E : (K → A) → I → Bool)
    (R : (I → Bool) → K → A) (t : ℕ) (H : Finset K) (m : K → A)
    (p : (K → A) → ℝ) (hp : ∀ z,0 ≤ p z)
    (k : (K → A) → (I → Bool) → ℝ) (hk : ∀ z x,0 ≤ k z x)
    (hk1 : ∀ z,∑ x,k z x=1) :
    (∑ z,p z*(∑ x ∈ goodWords C E R t z,k z x)) ≤
      (∑ x ∈ codeList C E R H m t,∑ z,p z*k z x)+
      ∑ z ∈ (validTuples C E R t).filter (fun z => ∃ i ∉ H,z i ≠ m i),p z := by
  classical
  let B := (validTuples C E R t).filter (fun z => ∃ i ∉ H,z i ≠ m i)
  let S := codeList C E R H m t
  have hpoint (z : K → A) :
      p z*(∑ x ∈ goodWords C E R t z,k z x) ≤
        (∑ x ∈ S,p z*k z x)+(if z ∈ B then p z else 0) := by
    by_cases hz : z ∈ B
    · rw [if_pos hz]
      have hle : (∑ x ∈ goodWords C E R t z,k z x) ≤ 1 := by
        rw [← hk1 z]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hk z x)
      have hnon : 0 ≤ ∑ x ∈ S,p z*k z x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hp z) (hk z x)
      linarith [mul_le_mul_of_nonneg_left hle (hp z)]
    · rw [if_neg hz,add_zero,Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (goodWords_subset_list C E R t H m z hz)
        (fun x _ _ => mul_nonneg (hp z) (hk z x))
  have hs := Finset.sum_le_sum (s := (univ : Finset (K → A))) (fun z _ => hpoint z)
  rw [Finset.sum_add_distrib,Finset.sum_comm,← Finset.sum_filter] at hs
  have hB : B = univ.filter (fun z => z ∈ validTuples C E R t ∧ ∃ i ∉ H,z i ≠ m i) := by
    ext z
    simp [B]
  change _ ≤ (∑ x ∈ S,∑ z,p z*k z x)+∑ z ∈ B,p z
  rw [hB]
  simpa [S,B] using hs

end Geometry

section Mixture
variable {I K A W : Type} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype W] [DecidableEq W]

/-- All component lists and their aggregate success are constructed from
the actual joint reconstruction/recovery probability and product mixture.
No assumed list-success or entropy bound occurs in the statement. -/
theorem robust_mixture_lists (C : Finset (I → Bool)) (D t b r : ℕ) (ht : 2*t < D)
    (E : (K → A) → I → Bool) (T : K → Recovery I A) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i,z j=z' j) → E z i=E z' i)
    (hL : ∀ i,(L i).card ≤ b) (hdepth : ∀ j,(T j).depth ≤ r)
    (hD : ∀ x ∈ C,∀ y ∈ C,x≠y → D≤hd x y)
    (ν : (K → A) → ℝ) (hν : ∀ z,0≤ν z) (hν1 : ∑ z,ν z=1)
    (k : (K → A) → (I → Bool) → ℝ) (hk : ∀ z x,0≤k z x)
    (hk1 : ∀ z,∑ x,k z x=1)
    (w : W → ℝ) (p : W → K → A → ℝ)
    (hw : ∀ j,0≤w j) (hp : ∀ j i a,0≤p j i a)
    (hmix : ∀ z,ν z=∑ j,w j*prodMass (p j) z)
    (eta : ℝ)
    (hs : 1-eta ≤ ∑ z,ν z*(∑ x ∈ goodWords C E (fun x j => (T j).eval x) t z,k z x)) :
    ∃ S : W → Finset (I → Bool),
      (∀ j,S j ⊆ C) ∧
      (∀ j,(S j).card ≤ min C.card (2^(r*(heavy L D t).card))) ∧
      (1-2*eta ≤ ∑ j,w j*(∑ x ∈ S j,∑ z,prodMass (p j) z*k z x)) ∧
      (D-2*t)*(heavy L D t).card ≤ b*Fintype.card I := by
  classical
  let R : (I → Bool) → K → A := fun x j => (T j).eval x
  let V := validTuples C E R t
  let H := heavy L D t
  have hmodes (j : W) (i : K) : ∃ a : A,∀ a',p j i a'≤p j i a := by
    obtain ⟨a,ha,hm⟩ := Finset.exists_max_image (univ : Finset A) (p j i) Finset.univ_nonempty
    exact ⟨a,fun a' => hm a' (Finset.mem_univ _)⟩
  choose m hm using hmodes
  let S : W → Finset (I → Bool) := fun j => codeList C E R H (m j) t
  let B : W → Finset (K → A) := fun j => V.filter (fun z => ∃ i ∉ H,z i≠m j i)
  have hmass : ∀ j z,0≤prodMass (p j) z := fun j z =>
    Finset.prod_nonneg fun i _ => hp j i (z i)
  have hlist : ∀ j,(S j).card ≤ min C.card (2^(r*H.card)) := by
    intro j
    apply list_card_binary_recovery C E R H (m j) D t r ht hD (fun i => (T i).leaves)
    · intro x _ i
      exact (T i).eval_mem_leaves x
    · intro i
      exact (T i).leaves_card_le.trans (Nat.pow_le_pow_right (by decide) (hdepth i))
  have hSsub : ∀ j,S j⊆C := by
    intro j x hx
    exact ((list_mem C E R H (m j) t x).mp hx).1
  have hvalid : 1-eta ≤ ∑ z ∈ V,ν z := by
    apply hs.trans
    calc
      _ ≤ ∑ z, if z∈V then ν z else 0 := by
        apply Finset.sum_le_sum
        intro z _
        have hv := mul_le_mul_of_nonneg_left (goodWords_mass_le_valid C E R t k hk hk1 z) (hν z)
        by_cases hz : z∈V
        · have hz' : z ∈ validTuples C E R t := hz
          simpa [hz,hz'] using hv
        · have hz' : z ∉ validTuples C E R t := hz
          simpa [hz,hz'] using hv
      _ = ∑ z ∈ V,ν z := by
        rw [← Finset.sum_filter]
        congr 1
        ext z
        simp
  have hinvalid : (∑ z ∈ univ \ V,ν z)≤eta := by
    have hh := Finset.sum_sdiff (f := ν) (Finset.subset_univ V)
    linarith
  have hbad : ∀ j,(∑ z ∈ B j,prodMass (p j) z)≤
      ∑ z ∈ univ \ V,prodMass (p j) z := by
    intro j
    exact valid_light_mode_mass C D t ht E R L hlocal hD (m j) (p j) (hp j) (hm j)
  have hbadTotal : (∑ j,w j*(∑ z ∈ B j,prodMass (p j) z))≤eta := by
    calc
      _ ≤ ∑ j,w j*(∑ z ∈ univ \ V,prodMass (p j) z) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbad j) (hw j)
      _ = ∑ z ∈ univ \ V,ν z := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        exact (hmix z).symm
      _ ≤ _ := hinvalid
  have hsuccess : 1-eta ≤ ∑ j,w j*(∑ z,prodMass (p j) z*
      (∑ x ∈ goodWords C E R t z,k z x)) := by
    calc
      _ ≤ ∑ z,ν z*(∑ x ∈ goodWords C E R t z,k z x) := hs
      _ = _ := by
        simp_rw [hmix,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
  have hterminal := Finset.sum_le_sum (s := (univ : Finset W)) (fun j _ =>
    mul_le_mul_of_nonneg_left
      (component_list_mass C E R t H (m j) (prodMass (p j)) (hmass j) k hk hk1) (hw j))
  simp only [mul_add,Finset.sum_add_distrib] at hterminal
  refine ⟨S,hSsub,hlist,?_,heavy_incidence_bound L b (D-2*t) hL⟩
  linarith

/-- The actual information and finite-mixture count at the heavy-list size. -/
theorem robust_mixture_information (C : Finset (I → Bool)) (hC : 2≤C.card)
    (D t b r : ℕ) (ht : 2*t < D)
    (E : (K → A) → I → Bool) (T : K → Recovery I A) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i,z j=z' j) → E z i=E z' i)
    (hL : ∀ i,(L i).card ≤ b) (hdepth : ∀ j,(T j).depth ≤ r)
    (hD : ∀ x ∈ C,∀ y ∈ C,x≠y → D≤hd x y)
    (ν : (K → A) → ℝ) (hν : ∀ z,0≤ν z) (hν1 : ∑ z,ν z=1)
    (k : (K → A) → (I → Bool) → ℝ) (hk : ∀ z x,0≤k z x)
    (hk1 : ∀ z,∑ x,k z x=1) (hks : ∀ z x,x∉C → k z x=0)
    (hunif : ∀ x,∑ z,ν z*k z x=if x∈C then 1/(C.card:ℝ) else 0)
    (w : W → ℝ) (p : W → K → A → ℝ)
    (hw : ∀ j,0≤w j) (hw1 : ∑ j,w j=1)
    (hp : ∀ j i a,0≤p j i a) (hp1 : ∀ j i,∑ a,p j i a=1)
    (hmix : ∀ z,ν z=∑ j,w j*prodMass (p j) z)
    (eta : ℝ) (heta : 0≤eta) (heta' : eta<1/2)
    (hs : 1-eta≤∑ z,ν z*(∑ x ∈ goodWords C E (fun x j => (T j).eval x) t z,k z x)) :
    let Λ : ℝ := min (C.card:ℝ) (2^(r*(heavy L D t).card):ℕ)
    max 0 ((1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λ)-Real.log 2) ≤
        H ν - ∑ j,w j*H (prodMass (p j)) ∧
    (1-2*eta)*(C.card:ℝ) ≤ (Fintype.card W:ℝ)*Λ := by
  classical
  obtain ⟨S,hS,hcard,hmass,hheavy⟩ :=
    robust_mixture_lists C D t b r ht E T L hlocal hL hdepth hD ν hν hν1 k hk hk1
      w p hw hp hmix eta hs
  let Λn : ℕ := min C.card (2^(r*(heavy L D t).card))
  let Λ : ℝ := Λn
  let v : W → (I → Bool) → ℝ := fun j x => ∑ z,prodMass (p j) z*k z x
  let a : W → ℝ := fun j => ∑ x ∈ S j,v j x
  have hΛ : 1≤Λ := by
    have hp : 0 < (2:ℕ)^(r*(heavy L D t).card) := by positivity
    have hn : 1≤Λn := le_min (by omega) (by omega)
    change (1:ℝ) ≤ (Λn:ℝ)
    exact_mod_cast hn
  have hM : 1≤(C.card:ℝ) := by exact_mod_cast (show 1≤C.card by omega)
  have hΛM : Λ≤(C.card:ℝ) := by
    change (Λn:ℝ) ≤ (C.card:ℝ)
    exact_mod_cast (show Λn ≤ C.card from min_le_left _ _)
  have hpos : ∀ j z,0≤prodMass (p j) z := fun j z =>
    Finset.prod_nonneg fun i _ => hp j i (z i)
  have hv : ∀ j x,0≤v j x := fun j x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hpos j z) (hk z x)
  have hv1 (j : W) : ∑ x,v j x=1 := by
    unfold v
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hk1,mul_one]
    exact prodMass_total (p j) (hp1 j)
  have hvs (j : W) (x : I → Bool) (hx : x∉C) : v j x=0 := by
    simp [v,hks _ _ hx]
  have hmixX (x : I → Bool) : ∑ j,w j*v j x=if x∈C then 1/(C.card:ℝ) else 0 := by
    rw [← hunif x]
    unfold v
    simp_rw [Finset.mul_sum,hmix,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hX : H (fun x => ∑ j,w j*v j x)=Real.log (C.card:ℝ) := by
    unfold H
    simp_rw [hmixX,apply_ite (f := negMulLog),Real.negMulLog_zero]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    have hC0 : (C.card:ℝ)≠0 := by positivity
    unfold negMulLog
    rw [one_div,Real.log_inv]
    field_simp
  have hentropy (j : W) :
      H (v j) ≤ Real.log 2+a j*Real.log Λ+(1-a j)*Real.log (C.card:ℝ) :=
    list_entropy C (S j) (hS j) (v j) (hv j) (hv1 j) (hvs j) Λ hΛ hM
      (by
        change ((S j).card:ℝ) ≤ (Λn:ℝ)
        exact_mod_cast hcard j)
  have havg := Finset.sum_le_sum (s := (univ : Finset W)) (fun j _ =>
    mul_le_mul_of_nonneg_left (hentropy j) (hw j))
  have ha : 1-2*eta≤∑ j,w j*a j := hmass
  have hgap : 0≤Real.log (C.card:ℝ)-Real.log Λ := by
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) hΛM)
  have hsum :
      (∑ j,w j*H (v j)) ≤ Real.log 2+Real.log (C.card:ℝ)-
        (∑ j,w j*a j)*(Real.log (C.card:ℝ)-Real.log Λ) := by
    calc
      _ ≤ ∑ j,w j*(Real.log 2+a j*Real.log Λ+(1-a j)*Real.log (C.card:ℝ)) := havg
      _ = _ := by
        simp only [mul_add,sub_mul,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib]
        simp only [one_mul]
        simp_rw [← mul_assoc]
        simp_rw [← Finset.sum_mul]
        rw [hw1]
        ring
  have hdp := channel_information_le w (fun j => prodMass (p j)) k hw hpos hk hk1
  have he : (fun z => ∑ j,w j*prodMass (p j) z)=ν := funext (fun z => (hmix z).symm)
  change H (fun x => ∑ j,w j*v j x)-∑ j,w j*H (v j) ≤
    H (fun z => ∑ j,w j*prodMass (p j) z)-∑ j,w j*H (prodMass (p j)) at hdp
  rw [hX,he] at hdp
  have hbound := mul_le_mul_of_nonneg_right ha hgap
  have hnon := entropy_perspective w (fun j => prodMass (p j)) hw hpos
    (fun j => prodMass_total (p j) (hp1 j))
  rw [hw1,Real.negMulLog_one,zero_add,he] at hnon
  have hcnt := finite_list_component_count C (Finset.card_pos.mp (by omega)) S
    (fun j x => w j*v j x) (fun j x => mul_nonneg (hw j) (hv j x))
    (fun x hx => by rw [hmixX,if_pos hx]) hS Λn hcard eta
    (by simpa only [← Finset.mul_sum] using hmass)
  have hout : max 0 ((1-2*eta)*(Real.log (C.card:ℝ)-Real.log Λ)-Real.log 2) ≤
    H ν-∑ j,w j*H (prodMass (p j)) ∧
    (1-2*eta)*(C.card:ℝ)≤(Fintype.card W:ℝ)*Λ :=
    ⟨max_le (by linarith) (by linarith),hcnt⟩
  simpa only [Λ,Λn,Nat.cast_min] using hout

end Mixture
end
end Nightfall.TC21
#print axioms Nightfall.TC21.robust_mixture_lists
#print axioms Nightfall.TC21.robust_mixture_information
