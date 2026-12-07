import GETensorCrossoverFiber
import GETensorSameHeadFiber

namespace Nightfall.GEv6.TensorAxis
open Classical

def PairFiber (L : ℕ) (t : BasisSites L → ZMod 2) :=
  { w : Sites L × Sites L // t = pairVector L w }

noncomputable instance pairFiberFintype (L : ℕ) (t : BasisSites L → ZMod 2) :
    Fintype (PairFiber L t) := by
  unfold PairFiber
  exact Fintype.ofFinite _

abbrev DistinctHeads := { p : Fin 3 × Fin 3 // p.1 ≠ p.2 }

theorem distinct_heads_card : Fintype.card DistinctHeads = 6 := by decide

theorem mixed_fiber_card_six (L : ℕ) (i j k : Fin 3) (x y z : Sites L)
    (hij : i≠j) (hki : k≠i) (hkj : k≠j) (hxy : x≠y)
    (hz : tensorCoefficient L x + tensorCoefficient L y = tensorCoefficient L z) :
    Fintype.card (PairFiber (L+1) (pairVector (L+1) ((i,x),(j,y)))) = 6 := by
  let p : Sites (L+1) × Sites (L+1) := ((i,x),(j,y))
  let heads : PairFiber (L+1) (pairVector (L+1) p) → DistinctHeads := fun w =>
    ⟨(w.val.1.1,w.val.2.1),by
      intro h
      obtain ⟨⟨⟨a,u⟩,⟨b,v⟩⟩,he⟩ := w
      change a=b at h
      subst b
      apply two_heads_probe_nonzero L i j a x y hij hxy
      change tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y) =
        tensorCoefficient (L+1) (a,u) + tensorCoefficient (L+1) (a,v) at he
      rw [he,two_heads_probe,if_pos rfl,if_pos rfl,zero_add]⟩
  have hi : Function.Injective heads := by
    intro u v he
    obtain ⟨⟨⟨a,x₁⟩,⟨b,y₁⟩⟩,hu⟩ := u
    obtain ⟨⟨⟨c,x₂⟩,⟨d,y₂⟩⟩,hv⟩ := v
    have h := congrArg Subtype.val he
    change (a,b) = (c,d) at h
    have ha : a=c := congrArg Prod.fst h
    have hb : b=d := congrArg Prod.snd h
    subst c
    subst d
    have hab : a≠b := (heads ⟨((a,x₁),(b,y₁)),hu⟩).property
    obtain ⟨hx,hy⟩ := mixed_head_pair_same_slots L a b x₁ y₁ x₂ y₂ hab (hu.symm.trans hv)
    subst x₂
    subst y₂
    rfl
  have hs : Function.Surjective heads := by
    rintro ⟨⟨a,b⟩,hab⟩
    obtain ⟨hc₁,hc₂⟩ := two_axis_crossover L i j k x y z hij hki hkj hz
    have hc₁' : pairVector (L+1) p = pairVector (L+1) ((i,z),(k,y)) := hc₁
    have hc₂' : pairVector (L+1) p = pairVector (L+1) ((j,z),(k,x)) := hc₂
    rcases distinct_head_choices i j k a b hij hki hkj hab with
      ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b
    · exact ⟨⟨p,rfl⟩,rfl⟩
    · exact ⟨⟨((j,y),(i,x)),pair_vector_swap (L+1) (j,y) (i,x)⟩,rfl⟩
    · exact ⟨⟨((i,z),(k,y)),hc₁'⟩,rfl⟩
    · exact ⟨⟨((k,y),(i,z)),hc₁'.trans (pair_vector_swap (L+1) (k,y) (i,z))⟩,rfl⟩
    · exact ⟨⟨((j,z),(k,x)),hc₂'⟩,rfl⟩
    · exact ⟨⟨((k,x),(j,z)),hc₂'.trans (pair_vector_swap (L+1) (k,x) (j,z))⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective heads ⟨hi,hs⟩)).trans distinct_heads_card

/-- The full ordered-pair fiber has cardinality six at distance two. -/
theorem distance_two_fiber_card (L : ℕ) (x y : Sites L)
    (hd : tensorSiteDistance L x y = 2) :
    Fintype.card (PairFiber L (pairVector L (x,y))) = 6 := by
  induction L with
  | zero => simp [tensorSiteDistance] at hd
  | succ L ih =>
    change Fin 3 × Sites L at x y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    by_cases hij : i=j
    · subst j
      have hd' : tensorSiteDistance L x y = 2 := by simpa [tensorSiteDistance] using hd
      let e : PairFiber (L+1) (pairVector (L+1) ((i,x),(i,y))) ≃
          PairFiber L (pairVector L (x,y)) :=
        { toFun := fun w =>
            ⟨(w.val.1.2,w.val.2.2),((pair_same_head_strip L i w.val.1.1 w.val.2.1
              x y w.val.1.2 w.val.2.2 (by omega)).1 w.property).2.2⟩
          invFun := fun w =>
            ⟨((i,w.val.1),(i,w.val.2)),(pair_same_head_strip L i i i x y w.val.1 w.val.2
              (by omega)).2 ⟨rfl,rfl,w.property⟩⟩
          left_inv := by
            rintro ⟨⟨⟨a,u⟩,⟨b,v⟩⟩,h⟩
            obtain ⟨ha,hb,_⟩ := (pair_same_head_strip L i a b x y u v (by omega)).1 h
            subst a
            subst b
            rfl
          right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
      exact (Fintype.card_congr e).trans (ih x y hd')
    · have hd' : tensorSiteDistance L x y = 1 := by
        have h : 1 + tensorSiteDistance L x y = 2 := by
          simpa [tensorSiteDistance,hij] using hd
        omega
      have hxy : x≠y := fun h => by
        have hz := (tensor_site_distance_zero L x y).2 h
        omega
      obtain ⟨z,hz⟩ := (tensor_pair_sum_pure_iff_distance_one L x y hxy).2 hd'
      have hk : ∃ k : Fin 3, k≠i ∧ k≠j := by
        have h : ∀ i j : Fin 3, i≠j → ∃ k : Fin 3, k≠i ∧ k≠j := by decide
        exact h i j hij
      obtain ⟨k,hki,hkj⟩ := hk
      exact mixed_fiber_card_six L i j k x y z hij hki hkj hxy hz

end Nightfall.GEv6.TensorAxis
