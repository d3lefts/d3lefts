import GETensorDistanceShell
import GETensorDistanceTwoFiber
import GETensorTwoBallPartition
import GETensorRankCountTransport

namespace Nightfall.GEv6.TensorAxis
open Classical

abbrev PairStratum (L : ℕ) (d : ℕ → Prop) :=
  {p : Sites L × Sites L // d (tensorSiteDistance L p.1 p.2)}

def stratumVector (L : ℕ) (d : ℕ → Prop) (p : PairStratum L d) :=
  pairVector L p.val

noncomputable instance pairStratumFintype (L : ℕ) (d : ℕ → Prop) :
    Fintype (PairStratum L d) := Fintype.ofFinite _

noncomputable instance stratumRangeFintype (L : ℕ) (d : ℕ → Prop) :
    Fintype (Set.range (stratumVector L d)) := Fintype.ofFinite _

theorem distance_two_image_count (L : ℕ) :
    Fintype.card (PairStratum L (· = 2)) =
      Fintype.card (Set.range (stratumVector L (· = 2))) * 6 := by
  classical
  let f := stratumVector L (· = 2)
  apply card_eq_image_card_mul_fiber f 6
  intro t
  obtain ⟨w,hw⟩ := t.property
  obtain ⟨⟨x,y⟩,hd⟩ := w
  change tensorSiteDistance L x y = 2 at hd
  change pairVector L (x,y) = t.val at hw
  let e := rank_stratum_image_fiber L (· = 2) t.val x y hw.symm (by
    intro u v he
    have hu : 2 ≤ tensorSiteDistance L u v := by
      by_contra! hh
      have hf : RankTwoExact L (pairVector L (x,y)) := ⟨x,y,by omega,rfl⟩
      have hh' : tensorSiteDistance L u v = 0 ∨ tensorSiteDistance L u v = 1 := by omega
      rcases hh' with hzero|hone
      · have huv := (tensor_site_distance_zero L u v).1 hzero
        subst v
        apply rank_two_exact_nonzero L _ hf
        rw [he]
        funext b
        change tensorCoefficient L u b + tensorCoefficient L u b = 0
        exact (show ∀ z : ZMod 2,z+z=0 by decide) _
      · have huv : u≠v := fun h => by
          have hz := (tensor_site_distance_zero L u v).2 h
          omega
        obtain ⟨z,hz⟩ := (tensor_pair_sum_pure_iff_distance_one L u v huv).2 hone
        exact rank_two_exact_nonpure L _ hf z (hz.symm.trans he.symm)
    exact (nonpure_pair_distance_strata L x y u v (by omega) hu he).1 hd)
  have he' : t.val = pairVector L (x,y) := hw.symm
  let e₀ : {p : Sites L × Sites L // t.val = pairVector L p} ≃ PairFiber L t.val := Equiv.refl _
  let ee : {w : PairStratum L (· = 2) // f w = t.val} ≃ PairFiber L t.val :=
    e.trans e₀
  have hh : Fintype.card {w : PairStratum L (· = 2) // f w = t.val} =
      Fintype.card (PairFiber L t.val) := Fintype.card_congr ee
  exact hh.trans (by
    change Fintype.card (PairFiber L t.val) = 6
    rw [he']
    exact distance_two_fiber_card L x y hd)

theorem far_image_count (L : ℕ) :
    Fintype.card (PairStratum L (fun k => 3 ≤ k)) =
      Fintype.card (Set.range (stratumVector L (fun k => 3 ≤ k))) * 2 := by
  classical
  let f := stratumVector L (fun k => 3 ≤ k)
  apply card_eq_image_card_mul_fiber f 2
  intro t
  obtain ⟨w,hw⟩ := t.property
  obtain ⟨⟨x,y⟩,hd⟩ := w
  change 3 ≤ tensorSiteDistance L x y at hd
  change pairVector L (x,y) = t.val at hw
  let e := rank_stratum_image_fiber L (fun k => 3 ≤ k) t.val x y hw.symm (by
    intro u v he
    rcases tensor_pair_far_unique L x y u v hd he with ⟨hu,hv⟩|⟨hu,hv⟩
    · subst u; subst v; exact hd
    · subst u; subst v
      simpa only [tensor_site_distance_comm L y x] using hd)
  have he' : t.val = pairVector L (x,y) := hw.symm
  let e₀ : {p : Sites L × Sites L // t.val = pairVector L p} ≃ PairFiber L t.val := Equiv.refl _
  let ee : {w : PairStratum L (fun k => 3 ≤ k) // f w = t.val} ≃ PairFiber L t.val :=
    e.trans e₀
  have hh : Fintype.card {w : PairStratum L (fun k => 3 ≤ k) // f w = t.val} =
      Fintype.card (PairFiber L t.val) := Fintype.card_congr ee
  exact hh.trans (by
    change Fintype.card (PairFiber L t.val) = 2
    rw [he']
    obtain ⟨e'⟩ := far_pair_fiber_equiv_bool L x y hd
    let eb : PairFiber L (pairVector L (x,y)) ≃ Bool := e'
    exact (Fintype.card_congr eb).trans (show Fintype.card Bool = 2 by decide))

theorem pair_shell_count (L k : ℕ) :
    Fintype.card (PairStratum L (· = k)) = 3^L * (2^k * L.choose k) := by
  classical
  let e : PairStratum L (· = k) ≃ (Σ x : Sites L, ↥(distanceShell L x k)) :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2,by
        simpa only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and] using p.property⟩⟩
      invFun := fun p => ⟨(p.1,p.2.val),by
        have hm := p.2.property
        simpa only [distanceShell,Finset.mem_filter,Finset.mem_univ,true_and] using hm⟩
      left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
      right_inv := by rintro ⟨x,y,h⟩; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [distance_shell_card,ternary_sites_card]

end Nightfall.GEv6.TensorAxis
