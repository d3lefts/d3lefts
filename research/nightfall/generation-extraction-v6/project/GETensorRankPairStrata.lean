import GETensorCrossoverFiber
import GETensorFarPairUnique

namespace Nightfall.GEv6.TensorAxis
open Classical

theorem tensor_site_distance_comm (L : ℕ) (x y : Sites L) :
    tensorSiteDistance L x y = tensorSiteDistance L y x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change Fin 3 × Sites L at x y
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    change (if a=b then 0 else 1) + tensorSiteDistance L x y =
      (if b=a then 0 else 1) + tensorSiteDistance L y x
    rw [ih x y]
    by_cases h : a=b
    · subst b; rfl
    · rw [if_neg h,if_neg (fun h' => h h'.symm)]

theorem far_pair_fiber_equiv_bool (L : ℕ) (x y : Sites L)
    (hd : 3 ≤ tensorSiteDistance L x y) :
    Nonempty ({w : Sites L × Sites L // pairVector L (x,y) = pairVector L w} ≃ Bool) := by
  have hxy : x≠y := by
    intro h
    have hz := (tensor_site_distance_zero L x y).2 h
    omega
  let f : Bool → {w : Sites L × Sites L // pairVector L (x,y) = pairVector L w}
    | false => ⟨(x,y),rfl⟩
    | true => ⟨(y,x),(pair_vector_swap L x y).symm⟩
  have hi : Function.Injective f := by
    intro a b he
    cases a <;> cases b
    · rfl
    · exact False.elim (hxy (congrArg (fun w => w.val.1) he))
    · exact False.elim (hxy (congrArg (fun w => w.val.1) he.symm))
    · rfl
  have hs : Function.Surjective f := by
    rintro ⟨⟨u,v⟩,he⟩
    rcases tensor_pair_far_unique L x y u v hd he with ⟨hu,hv⟩|⟨hu,hv⟩
    · subst u; subst v; exact ⟨false,rfl⟩
    · subst u; subst v; exact ⟨true,rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).symm⟩

/-- For actual nonpure row pairs, equality of sums cannot mix the
distance-two and distance-at-least-three strata. -/
theorem nonpure_pair_distance_strata (L : ℕ) (x y u v : Sites L)
    (hd : 2 ≤ tensorSiteDistance L x y)
    (hn : 2 ≤ tensorSiteDistance L u v)
    (he : pairVector L (x,y) = pairVector L (u,v)) :
    tensorSiteDistance L x y = 2 ↔ tensorSiteDistance L u v = 2 := by
  have hfar (x y u v : Sites L) (h₁ : tensorSiteDistance L x y = 2)
      (h₂ : 2 ≤ tensorSiteDistance L u v)
      (h : pairVector L (x,y) = pairVector L (u,v)) :
      tensorSiteDistance L u v = 2 := by
    by_contra hh
    have h' : 3 ≤ tensorSiteDistance L u v := by omega
    rcases tensor_pair_far_unique L u v x y h' h.symm with ⟨hu,hv⟩|⟨hu,hv⟩
    · subst u; subst v; exact hh h₁
    · subst u; subst v
      exact hh ((tensor_site_distance_comm L y x).trans h₁)
  exact ⟨fun h => hfar x y u v h hn he,fun h => hfar u v x y h hd he.symm⟩

end Nightfall.GEv6.TensorAxis
