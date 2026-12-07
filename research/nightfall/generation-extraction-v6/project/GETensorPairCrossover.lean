import GETensorPairMixedHead

namespace Nightfall.GEv6.TensorAxis
open Classical

theorem remaining_factor (i j k : Fin 3) (hij : i≠j) (hki : k≠i) (hkj : k≠j) :
    ternaryFactor k = ternaryFactor i + ternaryFactor j := by
  have h : ∀ i j k : Fin 3, i≠j → k≠i → k≠j →
      ternaryFactor k = ternaryFactor i + ternaryFactor j := by decide
  exact h i j k hij hki hkj

theorem mixed_head_pair_same_slots (L : ℕ) (i j : Fin 3) (x y u v : Sites L)
    (hij : i≠j) (he : tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y) =
      tensorCoefficient (L+1) (i,u) + tensorCoefficient (L+1) (j,v)) :
    x=u ∧ y=v := by
  have hx := congrArg (headProbe L j) he
  have hy := congrArg (headProbe L i) he
  simp only [two_heads_probe,if_neg hij.symm,if_neg hij,if_pos rfl,ite_true,add_zero,zero_add] at hx hy
  exact ⟨tensor_coefficient_injective L hx,tensor_coefficient_injective L hy⟩

/-- Existence of both other decompositions at a distinct-head, distance-one tail split. -/
theorem two_axis_crossover (L : ℕ) (i j k : Fin 3) (x y z : Sites L)
    (hij : i≠j) (hki : k≠i) (hkj : k≠j)
    (hz : tensorCoefficient L x + tensorCoefficient L y = tensorCoefficient L z) :
    let t := tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y)
    t = tensorCoefficient (L+1) (i,z) + tensorCoefficient (L+1) (k,y) ∧
    t = tensorCoefficient (L+1) (j,z) + tensorCoefficient (L+1) (k,x) := by
  dsimp only
  let hfac := remaining_factor i j k hij hki hkj
  constructor <;> funext q
  · change Fin 2 × BasisSites L at q
    obtain ⟨b,q⟩ := q
    have hs := congrFun hz q
    have h := congrFun hfac b
    change ternaryFactor i b * tensorCoefficient L x q +
      ternaryFactor j b * tensorCoefficient L y q =
      ternaryFactor i b * tensorCoefficient L z q +
      ternaryFactor k b * tensorCoefficient L y q
    change ternaryFactor k b = ternaryFactor i b + ternaryFactor j b at h
    change tensorCoefficient L x q + tensorCoefficient L y q = tensorCoefficient L z q at hs
    rw [← hs,h,mul_add,add_mul]
    generalize ternaryFactor i b = A
    generalize ternaryFactor j b = B
    generalize tensorCoefficient L x q = X
    generalize tensorCoefficient L y q = Y
    revert A B X Y
    decide
  · change Fin 2 × BasisSites L at q
    obtain ⟨b,q⟩ := q
    have hs := congrFun hz q
    have h := congrFun hfac b
    change ternaryFactor i b * tensorCoefficient L x q +
      ternaryFactor j b * tensorCoefficient L y q =
      ternaryFactor j b * tensorCoefficient L z q +
      ternaryFactor k b * tensorCoefficient L x q
    change ternaryFactor k b = ternaryFactor i b + ternaryFactor j b at h
    change tensorCoefficient L x q + tensorCoefficient L y q = tensorCoefficient L z q at hs
    rw [← hs,h,mul_add,add_mul]
    generalize ternaryFactor i b = A
    generalize ternaryFactor j b = B
    generalize tensorCoefficient L x q = X
    generalize tensorCoefficient L y q = Y
    revert A B X Y
    decide

end Nightfall.GEv6.TensorAxis
