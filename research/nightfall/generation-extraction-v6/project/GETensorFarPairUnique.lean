import GETensorPairMixedHead

namespace Nightfall.GEv6.TensorAxis
open Classical

theorem tensor_pair_far_unique (L : ℕ) (x y u v : Sites L)
    (hd : 3 ≤ tensorSiteDistance L x y)
    (he : tensorCoefficient L x + tensorCoefficient L y =
      tensorCoefficient L u + tensorCoefficient L v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  induction L with
  | zero => simp [tensorSiteDistance] at hd
  | succ L ih =>
    change Fin 3 × Sites L at x y u v
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨a,u⟩ := u
    obtain ⟨b,v⟩ := v
    by_cases hij : i=j
    · subst j
      have ht : 3 ≤ tensorSiteDistance L x y := by simpa [tensorSiteDistance] using hd
      have hxy : x≠y := by
        intro h
        have hz := (tensor_site_distance_zero L x y).2 h
        omega
      have hp := congrArg (headProbe L i) he
      rw [two_heads_probe,two_heads_probe] at hp
      simp only [if_pos rfl,ite_true,zero_add] at hp
      have hab : a=b := by
        by_contra hab'
        by_cases huv : u=v
        · have hd1 : tensorSiteDistance (L+1) (a,u) (b,v) = 1 := by
            have h0 := (tensor_site_distance_zero L u v).2 huv
            simp [tensorSiteDistance,hab',h0]
          have hn : ((a,u) : Sites (L+1)) ≠ (b,v) := fun h =>
            hab' (congrArg (fun q : Fin 3 × Sites L => q.1) h)
          obtain ⟨z,hz⟩ :=
            (tensor_pair_sum_pure_iff_distance_one (L+1) (a,u) (b,v) hn).2 hd1
          have hn' : ((i,x) : Sites (L+1)) ≠ (i,y) := fun h =>
            hxy (congrArg (fun q : Fin 3 × Sites L => q.2) h)
          have hh := (tensor_pair_sum_pure_iff_distance_one (L+1) (i,x) (i,y) hn').1
            ⟨z,he.trans hz⟩
          simp only [tensorSiteDistance,if_pos rfl,ite_true,zero_add] at hh
          omega
        · exact (two_heads_probe_nonzero L a b i u v hab' huv) (by rw [two_heads_probe]; exact hp.symm)
      subst b
      have huv : u≠v := by
        intro h
        subst v
        apply tensor_sum_ne_zero (L+1) (i,x) (i,y)
          (fun h => hxy (congrArg (fun q : Fin 3 × Sites L => q.2) h))
        rw [he]
        funext q
        change tensorCoefficient (L+1) (a,u) q + tensorCoefficient (L+1) (a,u) q = 0
        exact (show ∀ w : ZMod 2, w+w=0 by decide) _
      have hia : i=a := by
        by_contra h
        simp only [if_neg h] at hp
        exact tensor_sum_ne_zero L u v huv hp.symm
      subst a
      obtain ⟨k,hk⟩ := exists_ne i
      have hx := congrArg (headProbe L k) he
      simp only [two_heads_probe,if_neg hk] at hx
      rcases ih x y u v ht hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
    · have h : 3 ≤ 1 + tensorSiteDistance L x y := by
        simpa [tensorSiteDistance,hij] using hd
      have hxy : x≠y := by
        intro hh
        have h0 := (tensor_site_distance_zero L x y).2 hh
        omega
      have hn : tensorSiteDistance L x y ≠ 1 := by omega
      rcases tensor_pair_mixed_head_unique L i j a b x y u v hij hxy hn he with
        ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩

end Nightfall.GEv6.TensorAxis
