import GESlowLeakRoundedGridFiniteRows

namespace Nightfall.GEv6.InjectionLaw

private theorem cast_mapped_prod (s : List ℕ) (f : ℕ → ℕ) :
    ((s.map f).prod : ℝ) = (s.map (fun i => (f i : ℝ))).prod := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih]

private theorem product_of_divisions (s : List ℕ) (f g : ℕ → ℝ) :
    (s.map (fun i => f i/g i)).prod = (s.map f).prod / (s.map g).prod := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons,List.prod_cons,ih,div_mul_div_comm]

private theorem positive_mapped_product (s : List ℕ) (f : ℕ → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < (s.map f).prod := by
  induction s with
  | nil => simp
  | cons i s ih =>
      simp only [List.map_cons,List.prod_cons]
      exact mul_pos (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem rounded_grid_checked_natural (d i : ℕ) (hd : 2 ≤ d) (hd' : d < 64)
    (hi : 1 ≤ i) (hi' : i ≤ d) : roundedGridFiniteCheck d i = true := by
  let D : Fin 62 := ⟨d-2,by omega⟩
  let I : Fin (D.val+2) := ⟨i-1,by dsimp [D]; omega⟩
  have h := rounded_grid_finite_rows D I
  change roundedGridFiniteCheck (d-2+2) (i-1+1) = true at h
  rwa [show d-2+2=d by omega,show i-1+1=i by omega] at h

private theorem split_bool_and {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y <;> simp_all

theorem rounded_grid_finite_real_product (d i : ℕ) (hd : 2 ≤ d) (hd' : d < 64)
    (hi : 1 ≤ i) (hi' : i ≤ d) :
    (∀ j ∈ roundedGridOtherNodes d i, 0 < roundedGridTermDen d i j) ∧
    (((roundedGridOtherNodes d i).map (fun j =>
       ((j*j*d^3 : ℕ) : ℝ) / (roundedGridTermDen d i j : ℝ))).prod ≤ 2) := by
  let L := roundedGridOtherNodes d i
  let f : ℕ → ℕ := fun j => j*j*d^3
  let g : ℕ → ℕ := roundedGridTermDen d i
  have h := rounded_grid_checked_natural d i hd hd' hi hi'
  change (L.all (fun j => decide (0 < g j)) &&
    decide ((L.map f).prod ≤ 2*(L.map g).prod)) = true at h
  have hp := (split_bool_and h).1
  have hb := of_decide_eq_true ((split_bool_and h).2)
  have hpos (j : ℕ) (hj : j ∈ L) : 0 < g j :=
    of_decide_eq_true ((List.all_eq_true.mp hp) j hj)
  refine ⟨hpos,?_⟩
  change (L.map (fun j => (f j : ℝ)/(g j : ℝ))).prod ≤ 2
  rw [product_of_divisions,← cast_mapped_prod,← cast_mapped_prod]
  have hD : 0 < (((L.map g).prod : ℕ) : ℝ) := by
    rw [cast_mapped_prod]
    exact positive_mapped_product L _ (fun j hj => by exact_mod_cast hpos j hj)
  apply (div_le_iff₀ hD).2
  exact_mod_cast hb

end Nightfall.GEv6.InjectionLaw
