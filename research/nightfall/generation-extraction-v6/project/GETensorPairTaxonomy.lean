import GETensorRankBall

namespace Nightfall.GEv6.TensorAxis
open Classical

def tensorSiteDistance : (L : ℕ) → Sites L → Sites L → ℕ
  | 0, _, _ => 0
  | L+1, (i,x), (j,y) => (if i=j then 0 else 1) + tensorSiteDistance L x y

theorem tensor_site_distance_zero (L : ℕ) (x y : Sites L) :
    tensorSiteDistance L x y = 0 ↔ x=y := by
  induction L with
  | zero =>
    change PUnit at x y
    cases x
    cases y
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ L ih =>
    change Fin 3 × Sites L at x y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    change ((if i=j then 0 else 1) + tensorSiteDistance L x y = 0) ↔
      ((i,x) : Fin 3 × Sites L) = (j,y)
    by_cases h : i=j <;> simp [h,ih,Prod.mk.injEq]

theorem tensor_coefficient_has_one (L : ℕ) (x : Sites L) :
    ∃ b, tensorCoefficient L x b = 1 := by
  induction L with
  | zero => exact ⟨PUnit.unit,rfl⟩
  | succ L ih =>
    change Fin 3 × Sites L at x
    obtain ⟨i,x⟩ := x
    obtain ⟨v,hv⟩ := ih x
    have h : ∃ u, ternaryFactor i u=1 := by
      fin_cases i
      · exact ⟨0,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨0,by decide⟩
    obtain ⟨u,hu⟩ := h
    exact ⟨(u,v),by simp [tensorCoefficient,hu,hv]⟩

theorem tensor_coefficient_ne_zero (L : ℕ) (x : Sites L) :
    tensorCoefficient L x ≠ 0 := by
  obtain ⟨b,hb⟩ := tensor_coefficient_has_one L x
  intro he
  have h := congrFun he b
  rw [hb] at h
  exact one_ne_zero h

def headProbe (L : ℕ) (k : Fin 3) (f : BasisSites (L+1) → ZMod 2) (y : BasisSites L) :
    ZMod 2 := if k=0 then f (1,y) else if k=1 then f (0,y) else f (0,y)+f (1,y)

theorem head_probe_add (L : ℕ) (k : Fin 3) (a b : BasisSites (L+1) → ZMod 2) :
    headProbe L k (a+b) = headProbe L k a + headProbe L k b := by
  funext y
  unfold headProbe
  split_ifs
  · rfl
  · rfl
  · change (a (0,y) + b (0,y)) + (a (1,y) + b (1,y)) =
      a (0,y) + a (1,y) + (b (0,y) + b (1,y))
    ring

/-- Probe k annihilates precisely ternary factor k. Every surviving
one-dimensional factor contributes unit scaling because the field is F₂. -/
theorem head_probe_coefficient (L : ℕ) (k i : Fin 3) (x : Sites L) :
    headProbe L k (tensorCoefficient (L+1) (i,x)) =
      if k=i then 0 else tensorCoefficient L x := by
  funext y
  let a := tensorCoefficient L x y
  have h : ∀ (k i : Fin 3) (a : ZMod 2),
      (if k=0 then ternaryFactor i 1 * a else if k=1 then ternaryFactor i 0 * a else
        ternaryFactor i 0 * a+ternaryFactor i 1 * a) = if k=i then 0 else a := by decide
  simpa only [headProbe,tensorCoefficient,ite_apply,Pi.zero_apply] using h k i a

theorem tensor_coefficient_injective (L : ℕ) : Function.Injective (tensorCoefficient L) := by
  induction L with
  | zero =>
    intro x y _
    change PUnit at x y
    cases x <;> cases y <;> rfl
  | succ L ih =>
    intro x y he
    change Fin 3 × Sites L at x y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    have hij : i=j := by
      by_contra h
      have hp := congrArg (headProbe L i) he
      rw [head_probe_coefficient,head_probe_coefficient,if_pos rfl,if_neg h] at hp
      exact tensor_coefficient_ne_zero L y hp.symm
    subst j
    have hk : ∃ k : Fin 3,k≠i := exists_ne i
    obtain ⟨k,hk⟩ := hk
    have hp := congrArg (headProbe L k) he
    rw [head_probe_coefficient,head_probe_coefficient,if_neg hk,if_neg hk] at hp
    rw [ih hp]

theorem tensor_sum_ne_zero (L : ℕ) (x y : Sites L) (h : x≠y) :
    tensorCoefficient L x + tensorCoefficient L y ≠ 0 := by
  intro hz
  apply h (tensor_coefficient_injective L ?_)
  funext b
  have hb := congrFun hz b
  change tensorCoefficient L x b + tensorCoefficient L y b = 0 at hb
  have hdd : ∀ a b : ZMod 2, a+b=0 → a=b := by decide
  exact hdd _ _ hb

theorem third_factor_sum (i j : Fin 3) (h : i≠j) :
    ∃ k : Fin 3, ternaryFactor i + ternaryFactor j = ternaryFactor k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- The first cut of the all-depth pair taxonomy: a pair of distinct
pure rows collapses back to a pure row exactly at Hamming distance one. -/
theorem tensor_pair_sum_pure_iff_distance_one (L : ℕ) (x y : Sites L) (hne : x≠y) :
    (∃ z, tensorCoefficient L x + tensorCoefficient L y = tensorCoefficient L z) ↔
      tensorSiteDistance L x y = 1 := by
  induction L with
  | zero =>
    change PUnit at x y
    exact False.elim (hne (by cases x <;> cases y <;> rfl))
  | succ L ih =>
    change Fin 3 × Sites L at x y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    by_cases hij : i=j
    · subst j
      have hxy : x≠y := fun he => hne (by rw [he])
      have hd : tensorSiteDistance (L+1) (i,x) (i,y) = tensorSiteDistance L x y := by
        simp [tensorSiteDistance]
      rw [hd,← ih x y hxy]
      constructor
      · rintro ⟨z,hz⟩
        change Fin 3 × Sites L at z
        obtain ⟨a,z⟩ := z
        have ha : i=a := by
          by_contra hn
          have hp := congrArg (headProbe L i) hz
          rw [head_probe_add,head_probe_coefficient,head_probe_coefficient,head_probe_coefficient,
            if_pos rfl,if_neg hn,zero_add] at hp
          exact tensor_coefficient_ne_zero L z (by simpa using hp.symm)
        subst a
        obtain ⟨k,hk⟩ := exists_ne i
        have hp := congrArg (headProbe L k) hz
        rw [head_probe_add,head_probe_coefficient,head_probe_coefficient,head_probe_coefficient,
          if_neg hk,if_neg hk,if_neg hk] at hp
        exact ⟨z,hp⟩
      · rintro ⟨z,hz⟩
        refine ⟨(i,z),?_⟩
        funext b
        change Fin 2 × BasisSites L at b
        obtain ⟨v,b⟩ := b
        change ternaryFactor i v * tensorCoefficient L x b +
          ternaryFactor i v * tensorCoefficient L y b =
            ternaryFactor i v * tensorCoefficient L z b
        rw [← mul_add,show tensorCoefficient L x b + tensorCoefficient L y b =
          tensorCoefficient L z b from congrFun hz b]
    · have hd : tensorSiteDistance (L+1) (i,x) (j,y) = 1 + tensorSiteDistance L x y := by
        simp [tensorSiteDistance,hij]
      rw [hd]
      constructor
      · rintro ⟨z,hz⟩
        change Fin 3 × Sites L at z
        obtain ⟨a,z⟩ := z
        have hp := congrArg (headProbe L a) hz
        rw [head_probe_add,head_probe_coefficient,head_probe_coefficient,head_probe_coefficient,
          if_pos rfl] at hp
        by_cases ha : a=i
        · rw [if_pos ha,if_neg (ha.trans_ne hij),zero_add] at hp
          exact False.elim (tensor_coefficient_ne_zero L y hp)
        · by_cases hb : a=j
          · rw [if_neg ha,if_pos hb,add_zero] at hp
            exact False.elim (tensor_coefficient_ne_zero L x hp)
          · rw [if_neg ha,if_neg hb] at hp
            have hxy : x=y := by by_contra hn; exact tensor_sum_ne_zero L x y hn hp
            simp [(tensor_site_distance_zero L x y).2 hxy]
      · intro h
        have ht : tensorSiteDistance L x y = 0 := by omega
        have hxy := (tensor_site_distance_zero L x y).1 ht
        subst y
        obtain ⟨k,hk⟩ := third_factor_sum i j hij
        refine ⟨(k,x),?_⟩
        funext b
        change Fin 2 × BasisSites L at b
        obtain ⟨v,b⟩ := b
        change ternaryFactor i v * tensorCoefficient L x b +
          ternaryFactor j v * tensorCoefficient L x b =
            ternaryFactor k v * tensorCoefficient L x b
        rw [← add_mul,show ternaryFactor i v + ternaryFactor j v = ternaryFactor k v from congrFun hk v]

end Nightfall.GEv6.TensorAxis
