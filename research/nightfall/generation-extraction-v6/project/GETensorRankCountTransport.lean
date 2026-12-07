import GETensorRankPairStrata

namespace Nightfall.GEv6.TensorAxis
open Classical

section
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Count the actual image of a finite map by a certified uniform
number of preimages, without choosing representatives in the formula. -/
theorem card_eq_image_card_mul_fiber (f : A → B)
    [Fintype (Set.range f)] [∀ z : Set.range f, Fintype {a : A // f a = z.val}]
    (m : ℕ)
    (hm : ∀ z : Set.range f, Fintype.card {a : A // f a = z.val} = m) :
    Fintype.card A = Fintype.card (Set.range f) * m := by
  classical
  let e : A ≃ (Σ z : Set.range f, {a : A // f a = z.val}) :=
    { toFun := fun a => ⟨⟨f a,⟨a,rfl⟩⟩,⟨a,rfl⟩⟩
      invFun := fun a => a.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨z,hz⟩,⟨a,ha⟩⟩
        change f a = z at ha
        subst z
        rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [hm]

end

theorem rank_stratum_image_fiber (L : ℕ) (d : ℕ → Prop)
    (t : BasisSites L → ZMod 2) (x y : Sites L)
    (he : t = pairVector L (x,y))
    (ht : ∀ u v : Sites L, pairVector L (x,y) = pairVector L (u,v) →
      d (tensorSiteDistance L u v)) :
    { w : {p : Sites L × Sites L // d (tensorSiteDistance L p.1 p.2)} //
      pairVector L w.val = t } ≃
    { p : Sites L × Sites L // t = pairVector L p } :=
  { toFun := fun w => ⟨w.val.val,w.property.symm⟩
    invFun := fun p => ⟨⟨p.val,ht p.val.1 p.val.2 (he.symm.trans p.property)⟩,p.property.symm⟩
    left_inv := by rintro ⟨⟨p,hp⟩,h⟩; rfl
    right_inv := by rintro ⟨p,h⟩; rfl }

end Nightfall.GEv6.TensorAxis
