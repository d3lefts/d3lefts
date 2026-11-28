import WeightedSpectralRestoration

/-! Actual finite weight sets: derive the exceptional-pattern reduction from
pairwise support-distance inequalities, rather than assuming the counts. -/
set_option maxHeartbeats 4000000
namespace Nightfall.WeightedRestoration
open Finset

theorem fiber_weight_pattern {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (w : ι → ℕ) (d : ℕ) (hd : 2 ≤ d) (hc : 1 < F.card)
    (hw : ∀ i ∈ F, w i ≤ d)
    (hp : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 2*d-1 ≤ w i+w j) :
    ∃ l h : ℕ, l ≤ 1 ∧ l+h=F.card ∧
      (l=1 ↔ ∃ i ∈ F, w i=d-1) ∧
      (∑ i ∈ F, w i)=(d-1)*l+d*h ∧
      (∑ i ∈ F, 1/(w i:ℝ))=(l:ℝ)/(↑(d-1):ℝ)+(h:ℝ)/(d:ℝ) := by
  classical
  have hother (i : ι) (hi : i ∈ F) : ∃ j ∈ F, j ≠ i := by
    by_contra! hn
    have hs : F ⊆ {i} := by
      intro j hj
      exact Finset.mem_singleton.mpr (hn j hj)
    have hh := Finset.card_le_card hs
    simp at hh
    omega
  have hmin (i : ι) (hi : i ∈ F) : d-1 ≤ w i := by
    obtain ⟨j,hj,hji⟩ := hother i hi
    exact (weight_pair d _ _ (hw i hi) (hw j hj) (hp i hi j hj (Ne.symm hji))).1
  by_cases hlow : ∃ i ∈ F, w i=d-1
  · obtain ⟨i,hi,hwi⟩ := hlow
    let H := F.erase i
    have hH (j : ι) (hj : j ∈ H) : w j=d := by
      have hj' := Finset.mem_erase.mp hj
      have h := hp i hi j hj'.2 (Ne.symm hj'.1)
      have hmax := hw j hj'.2
      omega
    have hcard : H.card+1=F.card := by
      dsimp [H]
      rw [Finset.card_erase_of_mem hi]
      omega
    have hsum : (∑ j ∈ H, w j)=d*H.card := by
      calc
        _ = ∑ _j ∈ H, d := Finset.sum_congr rfl hH
        _ = _ := by simp [Nat.mul_comm]
    have hrec : (∑ j ∈ H, 1/(w j:ℝ))=(H.card:ℝ)/(d:ℝ) := by
      calc
        _ = ∑ _j ∈ H, 1/(d:ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hH j hj]
        _ = _ := by simp [div_eq_mul_inv]
    have hn := Finset.sum_erase_add F w hi
    have hr := Finset.sum_erase_add F (fun j => 1/(w j:ℝ)) hi
    change (∑ j ∈ H,w j)+w i = _ at hn
    change (∑ j ∈ H,1/(w j:ℝ))+1/(w i:ℝ) = _ at hr
    refine ⟨1,H.card,by omega,by omega,?_,?_,?_⟩
    · simp only [true_iff]
      exact ⟨i,hi,hwi⟩
    · rw [← hn,hsum,hwi]
      simp [Nat.add_comm]
    · rw [← hr,hrec,hwi]
      push_cast
      ring
  · have hall (i : ι) (hi : i ∈ F) : w i=d := by
      have h1 := hmin i hi
      have h2 := hw i hi
      have h3 : w i ≠ d-1 := fun h => hlow ⟨i,hi,h⟩
      omega
    refine ⟨0,F.card,by omega,by omega,?_,?_,?_⟩
    · simp [hlow]
    · calc
        _ = ∑ _i ∈ F,d := Finset.sum_congr rfl hall
        _ = _ := by simp [Nat.mul_comm]
    · calc
        _ = ∑ _i ∈ F,1/(d:ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hall i hi]
        _ = _ := by simp [div_eq_mul_inv]

theorem small_fiber_cap {ι : Type*} [DecidableEq ι] (F : Finset ι) (w : ι → ℕ)
    (hcard : F.card ≤ 1) (hw : ∀ i ∈ F, 1 ≤ w i) :
    ∑ i ∈ F, 1/(w i:ℝ) ≤ 1 := by
  calc
    _ ≤ ∑ _i ∈ F,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : (1:ℝ) ≤ w i := by exact_mod_cast hw i hi
      exact (div_le_iff₀ (by linarith : 0 < (w i:ℝ))).2 (by linarith)
    _ ≤ 1 := by simpa using (show (F.card:ℝ) ≤ 1 by exact_mod_cast hcard)

theorem high_fiber_cap {ι : Type*} [DecidableEq ι] (F : Finset ι) (w : ι → ℕ)
    (d : ℕ) (hd : 4 ≤ d) (hc : F.card ≤ 3)
    (hpos : ∀ i ∈ F, 1 ≤ w i) (hw : ∀ i ∈ F,w i≤d)
    (hp : ∀ i ∈ F, ∀ j ∈ F,i≠j → 2*d-1≤w i+w j) :
    ∑ i ∈ F,1/(w i:ℝ)≤1 := by
  by_cases hsmall : F.card ≤ 1
  · exact small_fiber_cap F w hsmall hpos
  obtain ⟨l,h,hl,hh,_,_,he⟩ := fiber_weight_pattern F w d (by omega) (by omega) hw hp
  rw [he]
  have hm : l+h≤3 := by omega
  have hld : (0:ℝ)<(↑(d-1):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hdd : (0:ℝ)<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hd' : (4:ℝ)≤d := by exact_mod_cast hd
  have hsub : (↑(d-1):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (show 1≤d by omega), Nat.cast_one]
  rw [hsub]
  rcases (show l=0 ∨ l=1 by omega) with rfl | rfl
  · simp only [Nat.cast_zero, zero_div,zero_add]
    apply (div_le_iff₀ hdd).2
    have h' : (h:ℝ)≤3 := by exact_mod_cast (show h≤3 by omega)
    linarith
  · simp only [Nat.cast_one]
    have h' : (h:ℝ)≤2 := by exact_mod_cast (show h≤2 by omega)
    have hbound : (h:ℝ)/(d:ℝ)≤2/(d:ℝ) := div_le_div_of_nonneg_right h' hdd.le
    linarith [high_degree_cap (d:ℝ) hd']

theorem cubic_fiber_cap {ι : Type*} [DecidableEq ι] (F : Finset ι) (w : ι → ℕ)
    (hc : F.card≤3) (hpos : ∀ i ∈ F,1≤w i) (hw : ∀ i ∈ F,w i≤3)
    (hp : ∀ i ∈ F,∀ j ∈ F,i≠j → 5≤w i+w j)
    (hex : ¬(F.card=3 ∧ ∃ i∈F,w i=2)) :
    ∑ i∈F,1/(w i:ℝ)≤1 := by
  by_cases hsmall : F.card≤1
  · exact small_fiber_cap F w hsmall hpos
  obtain ⟨l,h,hl,hh,hiff,_,he⟩ := fiber_weight_pattern F w 3 (by decide) (by omega) hw (by simpa using hp)
  have hm : l+h≤3 := by omega
  have hn : ¬(l=1 ∧ h=2) := by
    rintro ⟨h1,h2⟩
    apply hex
    exact ⟨by omega,by simpa using hiff.mp h1⟩
  rw [he]
  norm_num
  exact cubic_cap l h hl hm hn

theorem quadratic_fiber_cap {ι : Type*} [DecidableEq ι] (F : Finset ι) (w : ι → ℕ)
    (hc : F.card≤4) (hpos : ∀ i ∈ F,1≤w i) (hw : ∀ i ∈ F,w i≤2)
    (hp : ∀ i ∈ F,∀ j ∈ F,i≠j → 3≤w i+w j)
    (hex : ¬(F.card=4 ∧ ∃ i∈F,w i=1)) :
    ∑ i∈F,1/(w i:ℝ)≤2 := by
  by_cases hsmall : F.card≤1
  · exact (small_fiber_cap F w hsmall hpos).trans (by norm_num)
  obtain ⟨l,h,hl,hh,hiff,_,he⟩ := fiber_weight_pattern F w 2 (by decide) (by omega) hw (by simpa using hp)
  have hm : l+h≤4 := by omega
  have hn : ¬(l=1 ∧ h=3) := by
    rintro ⟨h1,h2⟩
    apply hex
    exact ⟨by omega,by simpa using hiff.mp h1⟩
  rw [he]
  norm_num
  exact quadratic_cap l h hl hm hn

#print axioms fiber_weight_pattern
#print axioms small_fiber_cap
#print axioms high_fiber_cap
#print axioms cubic_fiber_cap
#print axioms quadratic_fiber_cap
end Nightfall.WeightedRestoration
