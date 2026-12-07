import GETensorPairTaxonomy

namespace Nightfall.GEv6.TensorAxis
open Classical

theorem two_heads_probe (L : ℕ) (k i j : Fin 3) (x y : Sites L) :
    headProbe L k (tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y)) =
      (if k=i then 0 else tensorCoefficient L x) +
      (if k=j then 0 else tensorCoefficient L y) := by
  rw [head_probe_add,head_probe_coefficient,head_probe_coefficient]

theorem two_heads_probe_nonzero (L : ℕ) (i j k : Fin 3) (x y : Sites L)
    (hij : i≠j) (hxy : x≠y) :
    headProbe L k (tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y)) ≠ 0 := by
  rw [two_heads_probe]
  by_cases hi : k=i
  · rw [if_pos hi,if_neg (hi.trans_ne hij),zero_add]
    exact tensor_coefficient_ne_zero L y
  · by_cases hj : k=j
    · rw [if_neg hi,if_pos hj,add_zero]
      exact tensor_coefficient_ne_zero L x
    · rw [if_neg hi,if_neg hj]
      exact tensor_sum_ne_zero L x y hxy

/-- At the first split, when the two tails are two or more axes apart,
no other pair can give the same tensor. The third probe is a nonpure
tail and thus cannot appear as either summand of a new decomposition. -/
theorem tensor_pair_mixed_head_unique (L : ℕ) (i j a b : Fin 3) (x y u v : Sites L)
    (hij : i≠j) (hxy : x≠y) (hd : tensorSiteDistance L x y ≠ 1)
    (he : tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y) =
      tensorCoefficient (L+1) (a,u) + tensorCoefficient (L+1) (b,v)) :
    (i=a ∧ x=u ∧ j=b ∧ y=v) ∨ (i=b ∧ x=v ∧ j=a ∧ y=u) := by
  have hab : a≠b := by
    intro h
    subst b
    apply two_heads_probe_nonzero L i j a x y hij hxy
    rw [he,two_heads_probe,if_pos rfl,if_pos rfl,zero_add]
  have hpure (k : Fin 3) (hk : k=a ∨ k=b) :
      ∃ r, headProbe L k (tensorCoefficient (L+1) (i,x) +
        tensorCoefficient (L+1) (j,y)) = tensorCoefficient L r := by
    rcases hk with rfl|rfl
    · exact ⟨v,by rw [he,two_heads_probe,if_pos rfl,if_neg hab,zero_add]⟩
    · exact ⟨u,by rw [he,two_heads_probe,if_neg hab.symm,if_pos rfl,add_zero]⟩
  have hp (k : Fin 3) (hk : k=a ∨ k=b) : k=i ∨ k=j := by
    by_contra! hn
    obtain ⟨r,hr⟩ := hpure k hk
    rw [two_heads_probe,if_neg hn.1,if_neg hn.2] at hr
    exact hd ((tensor_pair_sum_pure_iff_distance_one L x y hxy).1 ⟨r,hr⟩)
  have ea := hp a (Or.inl rfl)
  have eb := hp b (Or.inr rfl)
  rcases ea with ea | ea <;> rcases eb with eb | eb
  · exact False.elim (hab (ea.trans eb.symm))
  · subst a
    subst b
    have hx := congrArg (headProbe L j) he
    have hy := congrArg (headProbe L i) he
    simp only [two_heads_probe,if_neg hij.symm,if_neg hij,if_pos rfl,ite_true,add_zero,zero_add] at hx hy
    exact Or.inl ⟨rfl,tensor_coefficient_injective L hx,rfl,tensor_coefficient_injective L hy⟩
  · subst a
    subst b
    have hx := congrArg (headProbe L j) he
    have hy := congrArg (headProbe L i) he
    simp only [two_heads_probe,if_neg hij.symm,if_neg hij,if_pos rfl,ite_true,add_zero,zero_add] at hx hy
    exact Or.inr ⟨rfl,tensor_coefficient_injective L hx,rfl,tensor_coefficient_injective L hy⟩
  · exact False.elim (hab (ea.trans eb.symm))

end Nightfall.GEv6.TensorAxis
