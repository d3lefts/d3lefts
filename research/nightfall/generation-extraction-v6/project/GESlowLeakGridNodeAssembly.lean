import GESlowLeakGridBaselAssembly
import GESlowLeakGridRoundedNodes

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial

noncomputable def gridNode (d i : ℕ) : ℝ :=
  if i=0 then 0 else (gridRoundedKey d i : ℝ)⁻¹

theorem grid_node_pos (d i : ℕ) (hd : 2 ≤ d) (hi : 0 < i) (hid : i ≤ d) :
    0 < gridNode d i := by
  rw [gridNode,if_neg hi.ne']
  apply inv_pos.mpr
  exact_mod_cast grid_rounded_key_pos (d:ℝ) (i:ℝ)
    (by exact_mod_cast hd) (by exact_mod_cast hi) (by exact_mod_cast hid)

theorem grid_node_strict (d i j : ℕ) (hd : 2 ≤ d) (hij : i < j) (hjd : j ≤ d) :
    gridNode d i < gridNode d j := by
  by_cases hi : i=0
  · simp only [hi,gridNode,if_true]
    simpa only [gridNode,if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hij))] using
      grid_node_pos d j hd (Nat.zero_lt_of_lt hij) hjd
  have hj : 0 < j := Nat.zero_lt_of_lt hij
  have hik := grid_rounded_key_descends (d:ℝ) (i:ℝ) (j:ℝ)
    (by exact_mod_cast Nat.pos_of_ne_zero hi)
    (by exact_mod_cast (Nat.succ_le_of_lt hij)) (by exact_mod_cast hjd)
  have hjk := grid_rounded_key_pos (d:ℝ) (j:ℝ) (by exact_mod_cast hd)
    (by exact_mod_cast hj) (by exact_mod_cast hjd)
  rw [gridNode,gridNode,if_neg hi,if_neg hj.ne']
  have hiK := grid_rounded_key_pos (d:ℝ) (i:ℝ)
    (by exact_mod_cast hd) (by exact_mod_cast (Nat.pos_of_ne_zero hi))
    (by exact_mod_cast (hij.le.trans hjd))
  have hiR : 0 < (gridRoundedKey d i:ℝ) := by exact_mod_cast hiK
  have hjR : 0 < (gridRoundedKey d j:ℝ) := by exact_mod_cast hjk
  exact (inv_lt_inv₀ hiR hjR).2 (by exact_mod_cast hik)

theorem rounded_grid_interpolate_of_product (d r : ℕ) (hd : 2 ≤ d) (hr : 0 < r)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d)
    (hzero : 0 ≤ p.eval 0 ∧ p.eval 0 ≤ 1)
    (hv : ∀ k : ℕ, 0 < k → 0 ≤ p.eval ((k:ℝ)⁻¹) ∧ p.eval ((k:ℝ)⁻¹) ≤ 1)
    (hprod : ∀ i ∈ Finset.Icc 1 d,
      (∏ j ∈ (Finset.Icc 1 d).erase i, gridNode d j / |gridNode d i - gridNode d j|) ≤ 2) :
    |p.eval ((r:ℝ)⁻¹)-p.eval 0| ≤ Real.pi^2*(d:ℝ)^3/(6*(r:ℝ)) := by
  let s := Finset.Icc 0 d
  have hs : s.erase 0 = Finset.Icc 1 d := by
    ext i
    simp only [s,Finset.mem_erase,Finset.mem_Icc]
    omega
  let x : ℝ := (r:ℝ)⁻¹
  have hx : 0 < x := by dsimp [x]; positivity
  have hpD : p.natDegree < s.card := by
    have hcard : s.card = d+1 := by simp [s]
    rw [hcard]; omega
  have h0 : 0 ∈ s := by simp [s]
  have hz : gridNode d 0=0 := by simp [gridNode]
  have hv' (i : ℕ) (his : i∈s) : 0≤p.eval (gridNode d i) ∧ p.eval (gridNode d i)≤1 := by
    by_cases hi : i=0
    · simpa only [hi,hz] using hzero
    have hdi : i ≤ d := (Finset.mem_Icc.mp his).2
    have hi' : 0 < i := Nat.pos_of_ne_zero hi
    rw [gridNode,if_neg hi]
    exact hv _ (grid_rounded_key_pos _ _ (by exact_mod_cast hd)
      (by exact_mod_cast hi') (by exact_mod_cast hdi))
  have hinj : Set.InjOn (gridNode d) s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((grid_node_strict d i j hd h (Finset.mem_Icc.mp hj).2).ne he)
    · exact h
    · exact False.elim ((grid_node_strict d j i hd h (Finset.mem_Icc.mp hi).2).ne he.symm)
  have hrR : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : x*(d:ℝ)^3*(Real.pi^2/6) = Real.pi^2*(d:ℝ)^3/(6*(r:ℝ)) := by
    dsimp [x]
    field_simp [hrR] <;> ring
  rw [← e]
  by_cases hsmall : x ≤ gridNode d 1
  · have hpos (i : ℕ) (hi : i∈s.erase 0) : 0 < gridNode d i := by
      rw [hs] at hi
      exact grid_node_pos d i hd (by have := (Finset.mem_Icc.mp hi).1; omega) (Finset.mem_Icc.mp hi).2
    have hkey (i : ℕ) (hi : i ∈ s.erase 0) : 2/gridNode d i ≤ (d:ℝ)^3/(i:ℝ)^2 := by
      rw [hs] at hi
      obtain ⟨hi1,hid⟩ := Finset.mem_Icc.mp hi
      have hpi : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
      have hraw : 0 ≤ gridRawKey d i := by unfold gridRawKey; positivity
      have hfloor : (gridRoundedKey d i:ℝ) ≤ gridRawKey d i := Nat.floor_le hraw
      rw [gridNode,if_neg (show i ≠ 0 by omega),div_inv_eq_mul]
      unfold gridRawKey at hfloor
      have hh := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ (2:ℝ) by norm_num)
      convert hh using 1 <;> ring
    have hmin (i : ℕ) (hi : i ∈ s.erase 0) : x ≤ gridNode d i := by
      rw [hs] at hi
      obtain ⟨hi1,hid⟩ := Finset.mem_Icc.mp hi
      rcases eq_or_lt_of_le hi1 with he | hl
      · simpa only [← he] using hsmall
      · exact hsmall.trans (grid_node_strict d 1 i hd hl hid).le
    have hcoef (i : ℕ) (hi : i ∈ s.erase 0) :
      (∏ j ∈ (s.erase i).erase 0, gridNode d j / |gridNode d i - gridNode d j|) ≤ 2 := by
      have he : (s.erase i).erase 0 = (s.erase 0).erase i := by
        ext j
        simp only [Finset.mem_erase]
        tauto
      rw [he,hs]
      rw [hs] at hi
      exact hprod i hi
    have h := reciprocal_grid_small_argument s (gridNode d) h0 hz hinj p hpD hv' x ((d:ℝ)^3)
      hx.le (by positivity) hpos hmin hkey hcoef
    exact h
  · have hbound : |p.eval x-p.eval 0| ≤ 1 := by
      have hpX := hv r hr
      rw [abs_le]
      dsimp [x]
      constructor <;> linarith [hpX.1,hpX.2,hzero.1,hzero.2]
    have hkey : (gridRoundedKey d 1:ℝ) ≤ (d:ℝ)^3/2 := by
      have hh := Nat.floor_le (show 0 ≤ gridRawKey (d:ℝ) 1 by unfold gridRawKey; positivity)
      simpa [gridRoundedKey,gridRawKey] using hh
    have hkey0 : 0 < (gridRoundedKey d 1:ℝ) := by
      exact_mod_cast grid_rounded_key_pos (d:ℝ) 1 (by exact_mod_cast hd) (by norm_num)
        (by exact_mod_cast (show 1 ≤ d by omega))
    have hmin : 2 ≤ x*(d:ℝ)^3 := by
      have hlt := lt_of_not_ge hsmall
      rw [gridNode,if_neg (by decide),← one_div] at hlt
      have hh : (1:ℝ) < x*(gridRoundedKey d 1:ℝ) := by
        apply (div_lt_iff₀ hkey0).mp
        simpa only [Nat.cast_one] using hlt
      have hmul := mul_le_mul_of_nonneg_left hkey hx.le
      linarith
    have hpi : (1/2:ℝ) ≤ Real.pi^2/6 := by
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
    have hh := mul_le_mul hmin hpi (by norm_num : 0≤(1/2:ℝ)) (by positivity : 0≤x*(d:ℝ)^3)
    apply hbound.trans
    linarith

end Nightfall.GEv6.InjectionLaw
