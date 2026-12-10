import GESlowLeakGridFiniteReal
import GESlowLeakGridRawRatio

namespace Nightfall.GEv6.InjectionLaw
open Finset

noncomputable def gridRawFactor (D i j : ℝ) : ℝ :=
  gridRawKey D i / (|gridRawKey D i - gridRawKey D j| - 1)

theorem rounded_grid_list_nodup (d i : ℕ) : (roundedGridOtherNodes d i).Nodup := by
  unfold roundedGridOtherNodes
  exact (List.nodup_range.map (show Function.Injective (fun x : ℕ => x+1) by
    intro x y h
    change x+1=y+1 at h
    omega)).filter _

theorem rounded_grid_list_toFinset (d i : ℕ) :
    (roundedGridOtherNodes d i).toFinset = (Finset.Icc 1 d).erase i := by
  ext j
  simp only [List.mem_toFinset,roundedGridOtherNodes,List.mem_filter,List.mem_map,
    List.mem_range,Finset.mem_erase,Finset.mem_Icc,bne_iff_ne]
  constructor
  · rintro ⟨⟨k,hk,hkj⟩,hne⟩
    exact ⟨hne,by omega,by omega⟩
  · rintro ⟨hn,h1,h2⟩
    exact ⟨⟨j-1,by omega,by omega⟩,hn⟩

theorem nat_square_distance_cast (i j : ℕ) :
    ((max (i*i) (j*j)-min (i*i) (j*j) : ℕ) : ℝ) = |(i:ℝ)^2-(j:ℝ)^2| := by
  rcases le_total (i*i) (j*j) with h | h
  · have hr : (i:ℝ)*(i:ℝ) ≤ (j:ℝ)*(j:ℝ) := by exact_mod_cast h
    have hn : (i:ℝ)^2-(j:ℝ)^2 ≤ 0 := by nlinarith
    rw [max_eq_right h,min_eq_left h,Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,
      abs_of_nonpos hn]
    ring
  · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,
      abs_of_nonneg (sub_nonneg.mpr (by simpa only [pow_two] using
        (show (j:ℝ)*(j:ℝ) ≤ (i:ℝ)*(i:ℝ) by exact_mod_cast h)))]
    ring

theorem grid_finite_coefficient_bound (d i : ℕ) (hd : 2 ≤ d) (hd' : d < 64)
    (hi : 1 ≤ i) (hi' : i ≤ d) :
    (∏ j ∈ (Finset.Icc 1 d).erase i, gridRawFactor d i j) ≤ 2 := by
  obtain ⟨hpos,hprod⟩ := rounded_grid_finite_real_product d i hd hd' hi hi'
  rw [← rounded_grid_list_toFinset, List.prod_toFinset _ (rounded_grid_list_nodup d i)]
  have he (j : ℕ) (hj : j ∈ roundedGridOtherNodes d i) :
      gridRawFactor d i j = ((j*j*d^3 : ℕ):ℝ)/(roundedGridTermDen d i j:ℝ) := by
    have hset : j ∈ (Finset.Icc 1 d).erase i := by
      rw [← rounded_grid_list_toFinset]
      simpa using hj
    obtain ⟨hne,hjI⟩ := Finset.mem_erase.mp hset
    obtain ⟨hj1,hjd⟩ := Finset.mem_Icc.mp hjI
    have hiR : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hjR : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hDen0 := hpos j hj
    have hle : 2*i*i*j*j ≤ (max (i*i) (j*j)-min (i*i) (j*j))*d^3 := by
      unfold roundedGridTermDen at hDen0
      omega
    have hDen : (roundedGridTermDen d i j:ℝ) =
      |(i:ℝ)^2-(j:ℝ)^2| * (d:ℝ)^3-2*(i:ℝ)^2*(j:ℝ)^2 := by
      unfold roundedGridTermDen
      rw [Nat.cast_sub hle,Nat.cast_mul,nat_square_distance_cast,Nat.cast_pow]
      push_cast
      ring
    have hgap : 0 < |gridRawKey d i - gridRawKey d j| - 1 := by
      have hq : 0 < (roundedGridTermDen d i j:ℝ) := by exact_mod_cast hDen0
      have heq := grid_absolute_raw_gap (d:ℝ) (i:ℝ) (j:ℝ) hdR hiR hjR
      rw [heq]
      have hDenP : 0 < 2*(i:ℝ)^2*(j:ℝ)^2 := by positivity
      apply sub_pos.mpr
      apply (lt_div_iff₀ hDenP).2
      rw [hDen] at hq
      nlinarith
    unfold gridRawFactor
    rw [(grid_raw_ratio_and_domain _ _ _ hdR hiR hjR hgap).2, hDen]
    push_cast
    ring
  rw [List.map_congr_left (fun j hj => he j hj)]
  exact hprod

end Nightfall.GEv6.InjectionLaw
