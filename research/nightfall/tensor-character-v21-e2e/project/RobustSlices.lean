import RobustProduct
import RobustList
import SynthesisWynerEntropy

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
open Nightfall.TensorCharacterV12.RobustProduct
open Nightfall.TensorCharacterV12.RobustList
open Nightfall.SynthesisWynerEntropy (Recovery)
set_option maxHeartbeats 20000000
noncomputable section

section Slices
variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- Heavy-coordinate conditioning for the isolated-product inequality.
The light mode is the same for every heavy assignment, as required by the
robust representation proof. No normalization assumption on the marginals
is needed for this inequality. -/
theorem sliced_mode_bound (V : Finset (K → A)) (H : Finset K) (m : K → A)
    (p : K → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i))
    (hiso : ∀ z ∈ V, ∀ z' ∈ V, ∀ i ∉ H,
      (∀ j, j ≠ i → z j = z' j) → z = z') :
    (∑ z ∈ V.filter (fun z => ∃ i ∉ H, z i ≠ m i), ∏ i, p i (z i)) ≤
      ∑ z ∈ univ \ V, ∏ i, p i (z i) := by
  classical
  let R : (K → A) → (H → A) := fun z i => z i
  let M : (H → A) → K → A := fun h i => if hi : i ∈ H then h ⟨i,hi⟩ else m i
  let Q : (H → A) → K → A → ℝ :=
    fun h i a => if i ∈ H then (if a = M h i then 1 else 0) else p i a
  let w : (H → A) → ℝ := fun h => ∏ i ∈ H, p i (M h i)
  let Vh : (H → A) → Finset (K → A) := fun h => V.filter (fun z => R z = h)
  let B := V.filter (fun z => ∃ i ∉ H, z i ≠ m i)
  have hweight : ∀ h, 0 ≤ w h := fun h => Finset.prod_nonneg (fun i _ => hp i _)
  have hq : ∀ h i a, 0 ≤ Q h i a := by
    intro h i a
    unfold Q
    split_ifs <;> first | norm_num | exact hp i a
  have hmode : ∀ h i a, Q h i a ≤ Q h i (M h i) := by
    intro h i a
    by_cases hi : i ∈ H
    · by_cases ha : a = M h i <;> simp [Q,hi,ha]
    · simpa [Q,M,hi] using hm i a
  have hVh (h : H → A) : Isolated (Vh h) := by
    intro z hz z' hz' i he
    obtain ⟨hzV,hzR⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz'V,hz'R⟩ := Finset.mem_filter.mp hz'
    by_cases hi : i ∈ H
    · funext j
      by_cases hj : j = i
      · subst j
        exact (congrFun hzR ⟨i,hi⟩).trans (congrFun hz'R ⟨i,hi⟩).symm
      · exact he j hj
    · exact hiso z hzV z' hz'V i hi he
  have hfactor (h : H → A) (z : K → A) :
      w h * (∏ i, Q h i (z i)) = if R z = h then (∏ i, p i (z i)) else 0 := by
    by_cases hz : R z = h
    · rw [if_pos hz]
      have he (i : K) (hi : i ∈ H) : z i = M h i := by
        simpa [M,hi] using congrFun hz ⟨i,hi⟩
      have hw : w h = ∏ i ∈ H, p i (z i) := by
        unfold w
        apply Finset.prod_congr rfl
        intro i hi
        rw [he i hi]
      have hQ : (∏ i, Q h i (z i)) = ∏ i ∈ univ \ H, p i (z i) := by
        calc
          _ = ∏ i ∈ univ \ H, Q h i (z i) := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            have hiH : i ∈ H := by
              by_contra hn
              exact hi (by simp [hn])
            simp [Q,hiH,he i hiH]
          _ = _ := by
            apply Finset.prod_congr rfl
            intro i hi
            simp [Q,(Finset.mem_sdiff.mp hi).2]
      rw [hw,hQ,mul_comm]
      exact Finset.prod_sdiff (s₁ := H) (s₂ := univ) (f := fun i => p i (z i))
        (Finset.subset_univ H)
    · rw [if_neg hz]
      have hex : ∃ i : H, z i ≠ h i := by
        by_contra! hn
        exact hz (funext hn)
      obtain ⟨i,hi⟩ := hex
      have hz0 : Q h i.val (z i.val) = 0 := by simp [Q,M,i.property,hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i.val) hz0,mul_zero]
  have hbad (h : H → A) (z : K → A) (hz : R z = h) :
      z ≠ M h ↔ ∃ i ∉ H, z i ≠ m i := by
    constructor
    · intro hne
      by_contra! hn
      apply hne
      funext i
      by_cases hi : i ∈ H
      · simpa [M,hi] using congrFun hz ⟨i,hi⟩
      · simpa [M,hi] using hn i hi
    · rintro ⟨i,hi,hne⟩ he
      exact hne (by simpa [M,hi] using congrFun he i)
  have hsets (h : H → A) : (Vh h).erase (M h) = B.filter (fun z => R z = h) := by
    ext z
    simp only [Vh,B,Finset.mem_erase,Finset.mem_filter]
    constructor
    · rintro ⟨hne,hzV,hzR⟩
      exact ⟨⟨hzV,(hbad h z hzR).mp hne⟩,hzR⟩
    · rintro ⟨⟨hzV,hbad'⟩,hzR⟩
      exact ⟨(hbad h z hzR).mpr hbad',hzV,hzR⟩
  have hbound (h : H → A) :
      (∑ z ∈ B, if R z = h then (∏ i, p i (z i)) else 0) ≤
        ∑ z ∈ univ \ V, if R z = h then (∏ i, p i (z i)) else 0 := by
    have hh := mul_le_mul_of_nonneg_left
      (isolated_product_mass (Vh h) (M h) (Q h) (hq h) (hmode h) (hVh h)) (hweight h)
    simp_rw [Finset.mul_sum,hfactor] at hh
    rw [hsets,Finset.sum_filter] at hh
    have hL : (∑ z ∈ B, if R z = h then
          (if R z = h then (∏ i, p i (z i)) else 0) else 0) =
          ∑ z ∈ B, if R z = h then (∏ i, p i (z i)) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> rfl
    rw [hL] at hh
    have hR : (∑ z ∈ univ \ V, if R z = h then (∏ i, p i (z i)) else 0) =
        ∑ z ∈ univ \ Vh h, if R z = h then (∏ i, p i (z i)) else 0 := by
      apply Finset.sum_subset
      · intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        intro hv
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mp hv).1
      · intro z hz hn
        have hzV : z ∈ V := by
          by_contra hnv
          exact hn (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnv⟩)
        have hne : R z ≠ h := by
          intro he
          exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzV,he⟩)
        simp [hne]
    rwa [← hR] at hh
  have hs := Finset.sum_le_sum (s := (univ : Finset (H → A))) (fun h _ => hbound h)
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset (H → A)))] at hs
  simpa [B] using hs

end Slices

section Valid
variable {I K A : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A]

def validTuples (C : Finset (I → Bool)) (E : (K → A) → I → Bool)
    (R : (I → Bool) → K → A) (t : ℕ) : Finset (K → A) := by
  classical
  exact univ.filter (fun z => ∃ x ∈ C, R x = z ∧ hd (E z) x ≤ t)

def heavy (L : I → Finset K) (D t : ℕ) : Finset K :=
  univ.filter (fun i => D - 2*t ≤ (incidence L i).card)

/-- The actual code geometry makes every fixed-heavy valid slice isolated. -/
theorem valid_light_isolated (C : Finset (I → Bool)) (D t : ℕ) (ht : 2*t < D)
    (E : (K → A) → I → Bool) (R : (I → Bool) → K → A) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (z : K → A) (hz : z ∈ validTuples C E R t)
    (z' : K → A) (hz' : z' ∈ validTuples C E R t)
    (i : K) (hi : i ∉ heavy L D t) (he : ∀ j, j ≠ i → z j = z' j) : z = z' := by
  classical
  obtain ⟨x,hx,hr,hE⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨x',hx',hr',hE'⟩ := (Finset.mem_filter.mp hz').2
  have hi' : (incidence L i).card < D - 2*t := by
    by_contra! h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact robust_light_pair (↑C : Set (I → Bool)) D t E R L hlocal
    (fun x hx y hy hne => hD x hx y hy hne) i (by omega)
    z z' x x' hx hx' hr hr' hE hE' he

theorem valid_light_mode_mass (C : Finset (I → Bool)) (D t : ℕ) (ht : 2*t < D)
    (E : (K → A) → I → Bool) (R : (I → Bool) → K → A) (L : I → Finset K)
    (hlocal : ∀ i z z', (∀ j ∈ L i, z j = z' j) → E z i = E z' i)
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hd x y)
    (m : K → A) (p : K → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i)) :
    (∑ z ∈ (validTuples C E R t).filter (fun z => ∃ i ∉ heavy L D t, z i ≠ m i),
        ∏ i, p i (z i)) ≤ ∑ z ∈ univ \ validTuples C E R t, ∏ i, p i (z i) :=
  sliced_mode_bound (validTuples C E R t) (heavy L D t) m p hp hm
    (valid_light_isolated C D t ht E R L hlocal hD)

end Valid
end
end Nightfall.TC21
#print axioms Nightfall.TC21.sliced_mode_bound
#print axioms Nightfall.TC21.valid_light_mode_mass
