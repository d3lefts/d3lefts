import GETensorPairMixedHead

namespace Nightfall.GEv6.TensorAxis
open Classical

/-- Adding the same leading site label to both summands preserves exactly
the full decomposition fiber for every nonpure two-site sum. -/
theorem pair_same_head_strip (L : ℕ) (i a b : Fin 3) (x y u v : Sites L)
    (hd : 2 ≤ tensorSiteDistance L x y) :
    (tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (i,y) =
      tensorCoefficient (L+1) (a,u) + tensorCoefficient (L+1) (b,v)) ↔
    a=i ∧ b=i ∧ tensorCoefficient L x + tensorCoefficient L y =
      tensorCoefficient L u + tensorCoefficient L v := by
  constructor
  · intro he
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
    exact ⟨rfl,rfl,hx⟩
  · rintro ⟨ha,hb,he⟩
    subst a
    subst b
    funext q
    change Fin 2 × BasisSites L at q
    obtain ⟨k,q⟩ := q
    change ternaryFactor i k * tensorCoefficient L x q +
      ternaryFactor i k * tensorCoefficient L y q =
      ternaryFactor i k * tensorCoefficient L u q +
      ternaryFactor i k * tensorCoefficient L v q
    rw [← mul_add,← mul_add]
    exact congrArg (fun w : ZMod 2 => ternaryFactor i k * w) (congrFun he q)

end Nightfall.GEv6.TensorAxis
