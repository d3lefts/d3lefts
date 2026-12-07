import GETensorPairTaxonomy

namespace Nightfall.GEv6.TensorAxis
open Classical Finset

noncomputable def distanceShell (L : ℕ) (x : Sites L) (k : ℕ) : Finset (Sites L) :=
  Finset.univ.filter (fun y => tensorSiteDistance L x y = k)

theorem distance_shell_zero_card (L : ℕ) (x : Sites L) :
    (distanceShell L x 0).card = 1 := by
  have h : distanceShell L x 0 = {x} := by
    ext y
    simp [distanceShell,tensor_site_distance_zero,eq_comm]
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
    change Fin 3 × Sites L at w
    obtain ⟨j,y⟩ := w
    by_cases hij : i=j
    · subst j
      simp [A,B,E,distanceShell,tensorSiteDistance]
    · have hji : j≠i := hij.symm
      simp [A,B,E,distanceShell,tensorSiteDistance,hij,hji] <;> omega
  rw [hu,Finset.card_union_of_disjoint hd]
  simp [A,B,Finset.card_product,he]

/-- All-depth Hamming spheres over the actual ternary site type. -/
theorem distance_shell_card (L : ℕ) (x : Sites L) (k : ℕ) :
    (distanceShell L x k).card = 2^k * L.choose k := by
  induction L generalizing k with
  | zero =>
    cases k with
    | zero => simp [distance_shell_zero_card]
    | succ k => simp [distanceShell,tensorSiteDistance]
  | succ L ih =>
    change Fin 3 × Sites L at x
    obtain ⟨i,x⟩ := x
    cases k with
    | zero => simp [distance_shell_zero_card]
    | succ k =>
      rw [distance_shell_succ_card,ih x,ih x,Nat.choose_succ_succ,pow_succ] <;> ring

end Nightfall.GEv6.TensorAxis
