import RobustGeometry
import RobustProductModels
namespace Nightfall.TensorCharacterV12.RobustProduct
open Finset
open Nightfall.TensorCharacterV12.RobustGeometry
set_option maxHeartbeats 15000000
theorem positive_mem {A : Type*} [Fintype A] [DecidableEq A] (v : A → ℝ) (a : A) :
    a ∈ positiveSet v ↔ 0 < v a := by
  classical
  simp [positiveSet]

theorem mode_cone {A : Type*} [Fintype A] [DecidableEq A]
    (m : A) (p : A → ℝ) (F : (A → ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∀ a, p a ≤ p m)
    (hF : ∀ S : Finset A, m ∈ S → 0 ≤ F (indicator S)) :
    0 ≤ F p := by
  classical
  have aux : ∀ n : ℕ, ∀ v : A → ℝ, (positiveSet v).card = n →
      (∀ a, 0 ≤ v a) → (∀ a, v a ≤ v m) → 0 ≤ F v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hv0 hvm
      by_cases hP : (positiveSet v).Nonempty
      · let vals := (positiveSet v).image v
        have hvals : vals.Nonempty := hP.image v
        let c := vals.min' hvals
        have hc : c ∈ vals := Finset.min'_mem vals hvals
        obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
        have hcpos : 0 < c := hac ▸ (positive_mem v a).mp ha
        have hmin (b : A) (hb : b ∈ positiveSet v) : c ≤ v b :=
          Finset.min'_le vals _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
        have hmP : m ∈ positiveSet v :=
          (positive_mem v m).mpr ((positive_mem v a).mp ha |>.trans_le (hvm a))
        let q : A → ℝ := fun b => v b - c * indicator (positiveSet v) b
        have hq0 (b : A) : 0 ≤ q b := by
          by_cases hb : b ∈ positiveSet v
          · simp only [q,indicator,if_pos hb,mul_one]
            exact sub_nonneg.mpr (hmin b hb)
          · simpa [q,indicator,hb] using hv0 b
        have hqmode (b : A) : q b ≤ q m := by
          by_cases hb : b ∈ positiveSet v
          · simp only [q,indicator,if_pos hb,if_pos hmP,mul_one]
            exact sub_le_sub_right (hvm b) c
          · have hz : v b = 0 :=
              le_antisymm (le_of_not_gt (fun h => hb ((positive_mem v b).mpr h))) (hv0 b)
            simpa [q,indicator,hb,hz] using hq0 m
        have hqa : q a = 0 := by simp [q,indicator,ha,hac]
        have hsub : positiveSet q ⊆ (positiveSet v).erase a := by
          intro b hb
          have hqb := (positive_mem q b).mp hb
          apply Finset.mem_erase.mpr
          refine ⟨?_,?_⟩
          · intro he
            subst b
            rw [hqa] at hqb
            exact (lt_irrefl 0) hqb
          · by_contra hn
            have hnp : ¬ 0 < v b := fun h => hn ((positive_mem v b).mpr h)
            have hqv : q b = v b := by simp [q,indicator,hn]
            exact hnp (hqv ▸ hqb)
        have hlt : (positiveSet q).card < n := by
          have hs := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha, hv] at hs
          have hpos : 0 < n := hv ▸ Finset.card_pos.mpr hP
          omega
        have hqF := ih _ hlt q rfl hq0 hqmode
        have hdecomp : v = q + c • indicator (positiveSet v) := by
          funext b
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,q]
          ring
        rw [hdecomp,map_add,map_smul,smul_eq_mul]
        exact add_nonneg hqF (mul_nonneg hcpos.le (hF _ hmP))
      · have hz : v = 0 := by
          funext a
          have hn : ¬ 0 < v a := fun h => hP ⟨a,(positive_mem v a).mpr h⟩
          exact le_antisymm (le_of_not_gt hn) (hv0 a)
        rw [hz,map_zero]
  exact aux _ p rfl hp hm

theorem indicator_product {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (x : K → A) :
    (∏ i, indicator (R i) (x i)) = if x ∈ rectangle R then 1 else 0 := by
  classical
  by_cases hx : x ∈ rectangle R
  · have hi := (rectangle_mem R x).mp hx
    simp [indicator,hi,hx]
  · have h : ∃ i, x i ∉ R i := by
      by_contra! h
      exact hx ((rectangle_mem R x).mpr h)
    obtain ⟨i,hi⟩ := h
    have hz : indicator (R i) (x i) = 0 := by simp [indicator,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [hx]

theorem uniform_mode_gap {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (R : K → Finset A) (U : Finset (K → A)) (m : K → A)
    (hm : ∀ i, m i ∈ R i) (hiso : Isolated U) :
    0 ≤ modeGap U m (fun i => indicator (R i)) := by
  classical
  let V := U ∩ rectangle R
  have hV : V ⊆ rectangle R := Finset.inter_subset_right
  have hiV : Isolated V := by
    intro x hx y hy i he
    exact hiso x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 i he
  have hcard := rectangle_mode_bound R V m hm hV hiV
  have hleft : ((U.erase m).filter fun x => x ∈ rectangle R) = V.erase m := by
    ext x
    simp [V,and_assoc,and_left_comm,and_comm]
  have hright : ((univ \ U).filter fun x => x ∈ rectangle R) = rectangle R \ V := by
    ext x
    by_cases hx : x ∈ rectangle R <;> simp [V,hx,and_comm]
  unfold modeGap
  simp_rw [indicator_product]
  rw [← Finset.sum_filter,← Finset.sum_filter,hright,hleft]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact sub_nonneg.mpr (by exact_mod_cast hcard)

theorem mode_gap_update {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ) (i : K) (v : A → ℝ) :
    modeGap U m (Function.update p i v) = gapLinear U m p i v := by
  classical
  have h (x : K → A) : (∏ j, (Function.update p i v) j (x j)) =
      v (x i) * ∏ j ∈ univ.erase i, p j (x j) := by
    calc
      _ = ∏ j ∈ insert i ((univ : Finset K).erase i), (Function.update p i v) j (x j) := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = _ := by
        rw [Finset.prod_insert (by simp)]
        simp only [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold modeGap
  simp_rw [h]
  rfl

theorem product_mode_bound {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i))
    (hiso : Isolated U) :
    0 ≤ modeGap U m p := by
  classical
  have aux : ∀ S : Finset K, ∀ p : K → A → ℝ,
      (∀ i a, 0 ≤ p i a) → (∀ i a, p i a ≤ p i (m i)) →
      (∀ i ∉ S, ∃ R : Finset A, m i ∈ R ∧ p i = indicator R) →
      0 ≤ modeGap U m p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro p hp hm hr
      choose R hR hP using fun i => hr i (by simp)
      have he : p = fun i => indicator (R i) := funext hP
      rw [he]
      exact uniform_mode_gap R U m hR hiso
    | @insert i S hi ih =>
      intro p hp hm hr
      let F := gapLinear U m p i
      have hF (R : Finset A) (hR : m i ∈ R) : 0 ≤ F (indicator R) := by
        let q := Function.update p i (indicator R)
        have hq0 (j : K) (a : A) : 0 ≤ q j a := by
          by_cases hj : j = i
          · subst j
            by_cases ha : a ∈ R <;> simp [q,indicator,ha]
          · simpa [q,Function.update_of_ne hj] using hp j a
        have hqm (j : K) (a : A) : q j a ≤ q j (m j) := by
          by_cases hj : j = i
          · subst j
            by_cases ha : a ∈ R <;> simp [q,indicator,hR,ha]
          · simpa [q,Function.update_of_ne hj] using hm j a
        have hqr (j : K) (hj : j ∉ S) : ∃ T : Finset A, m j ∈ T ∧ q j = indicator T := by
          by_cases hji : j = i
          · subst j
            exact ⟨R,hR,by simp [q]⟩
          · obtain ⟨T,hT,hpT⟩ := hr j (by simp [hji,hj])
            exact ⟨T,hT,by simpa [q,Function.update_of_ne hji] using hpT⟩
        have h := ih q hq0 hqm hqr
        change 0 ≤ modeGap U m (Function.update p i (indicator R)) at h
        rw [mode_gap_update] at h
        exact h
      have h := mode_cone (m i) (p i) F (hp i) (hm i) hF
      have he : Function.update p i (p i) = p := by
        funext j
        by_cases hj : j = i <;> simp [Function.update,hj]
      change 0 ≤ gapLinear U m p i (p i) at h
      rw [← mode_gap_update,he] at h
      exact h
  exact aux univ p hp hm (by simp)

theorem isolated_product_mass {K A : Type*} [Fintype K] [Fintype A] [DecidableEq K] [DecidableEq A]
    (U : Finset (K → A)) (m : K → A) (p : K → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hm : ∀ i a, p i a ≤ p i (m i))
    (hiso : Isolated U) :
    (∑ x ∈ U.erase m, ∏ i, p i (x i)) ≤ ∑ x ∈ univ \ U, ∏ i, p i (x i) := by
  classical
  exact sub_nonneg.mp (product_mode_bound U m p hp hm hiso)
end Nightfall.TensorCharacterV12.RobustProduct
