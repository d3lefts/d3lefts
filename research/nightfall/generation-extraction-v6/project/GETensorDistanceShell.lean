import GETensorPairTaxonomy

namespace Nightfall.GEv6.TensorAxis
open Classical Finset

noncomputable def distanceShell (L : ℕ) (x : Sites L) (k : ℕ) : Finset (Sites L) :=
  Finset.univ.filter (fun y => tensorSiteDistance L x y = k)

theorem distance_shell_zero_card (L : ℕ) (x : Sites L) :
    (distanceShell L x 0).card = 1 := by
  have h : distanceShell L x 0 = {x} := by
    ext y
    simp only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact (tensor_site_distance_zero L x y).trans eq_comm
  rw [h,Finset.card_singleton]

theorem distance_shell_succ_card (L k : ℕ) (i : Fin 3) (x : Sites L) :
    (distanceShell (L+1) (i,x) (k+1)).card =
      (distanceShell L x (k+1)).card + 2 * (distanceShell L x k).card := by
  let E : Finset (Fin 3) := Finset.univ.erase i
  have he : E.card = 2 := by
    change (Finset.univ.erase i).card = 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)] <;> decide
  let A : Finset (Fin 3 × Sites L) := ({i} : Finset (Fin 3)).product (distanceShell L x (k+1))
  let B : Finset (Fin 3 × Sites L) := E.product (distanceShell L x k)
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨j,y⟩ hA hB
    have hij : j=i := by simpa [A] using (Finset.mem_product.mp hA).1
    have hne : j≠i := by simpa [B,E] using (Finset.mem_product.mp hB).1
    exact hne hij
  have hu : distanceShell (L+1) (i,x) (k+1) = A ∪ B := by
    ext w
    simp only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and]
    change Fin 3 × Sites L at w
    obtain ⟨j,y⟩ := w
    have hr : ((j,y) : Fin 3 × Sites L) ∈ A ∪ B ↔
        (j=i ∧ tensorSiteDistance L x y = k+1) ∨
        (j≠i ∧ tensorSiteDistance L x y = k) := by
      have hA : ((j,y) : Fin 3 × Sites L) ∈ A ↔
          j ∈ ({i} : Finset (Fin 3)) ∧ y ∈ distanceShell L x (k+1) :=
        Finset.mem_product
      have hB : ((j,y) : Fin 3 × Sites L) ∈ B ↔
          j ∈ E ∧ y ∈ distanceShell L x k :=
        Finset.mem_product
      have hAu : ((j,y) : Fin 3 × Sites L) ∈ A ↔
          j=i ∧ tensorSiteDistance L x y = k+1 := by
        exact hA.trans (and_congr Finset.mem_singleton
          (by simp only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and]))
      have hBu : ((j,y) : Fin 3 × Sites L) ∈ B ↔
          j≠i ∧ tensorSiteDistance L x y = k := by
        exact hB.trans (and_congr (by simp [E])
          (by simp only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and]))
      exact Finset.mem_union.trans (or_congr hAu hBu)
    change ((if i=j then 0 else 1) + tensorSiteDistance L x y = k+1) ↔
      ((j,y) : Fin 3 × Sites L) ∈ A ∪ B
    rw [hr]
    by_cases hij : i=j
    · subst j
      simp
    · have hji : j≠i := fun h => hij h.symm
      simp [hij,hji] <;> omega
  calc
    _ = (A ∪ B).card := congrArg Finset.card hu
    _ = _ := by rw [Finset.card_union_of_disjoint hd]; simp [A,B,Finset.card_product,he]

/-- All-depth Hamming spheres over the actual ternary site type. -/
theorem distance_shell_card (L : ℕ) (x : Sites L) (k : ℕ) :
    (distanceShell L x k).card = 2^k * L.choose k := by
  induction L generalizing k with
  | zero =>
    cases k with
    | zero => exact distance_shell_zero_card _ _
    | succ k => simp [distanceShell,tensorSiteDistance]
  | succ L ih =>
    change Fin 3 × Sites L at x
    obtain ⟨i,x⟩ := x
    cases k with
    | zero => exact distance_shell_zero_card _ _
    | succ k =>
      rw [distance_shell_succ_card,ih x,ih x,Nat.choose_succ_succ,pow_succ] <;> ring

end Nightfall.GEv6.TensorAxis
