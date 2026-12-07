import GETensorPairCrossover

namespace Nightfall.GEv6.TensorAxis
open Classical

def pairVector (L : ℕ) (w : Sites L × Sites L) : BasisSites L → ZMod 2 :=
  tensorCoefficient L w.1 + tensorCoefficient L w.2

theorem pair_vector_swap (L : ℕ) (x y : Sites L) :
    pairVector L (y,x) = pairVector L (x,y) := by
  exact add_comm _ _

theorem distinct_head_choices (i j k a b : Fin 3)
    (hij : i≠j) (hki : k≠i) (hkj : k≠j) (hab : a≠b) :
    (a=i ∧ b=j) ∨ (a=j ∧ b=i) ∨ (a=i ∧ b=k) ∨
    (a=k ∧ b=i) ∨ (a=j ∧ b=k) ∨ (a=k ∧ b=j) := by
  have h : ∀ i j k a b : Fin 3, i≠j → k≠i → k≠j → a≠b →
      (a=i ∧ b=j) ∨ (a=j ∧ b=i) ∨ (a=i ∧ b=k) ∨
      (a=k ∧ b=i) ∨ (a=j ∧ b=k) ∨ (a=k ∧ b=j) := by decide
  exact h i j k a b hij hki hkj hab

/-- Complete six-element ordered fiber at the first differing axis,
when the residual tails differ at exactly one axis. -/
theorem crossover_fiber_iff (L : ℕ) (i j k a b : Fin 3) (x y z u v : Sites L)
    (hij : i≠j) (hki : k≠i) (hkj : k≠j) (hxy : x≠y)
    (hz : tensorCoefficient L x + tensorCoefficient L y = tensorCoefficient L z) :
    pairVector (L+1) ((i,x),(j,y)) = pairVector (L+1) ((a,u),(b,v)) ↔
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((i,x),(j,y)) ∨
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((j,y),(i,x)) ∨
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((i,z),(k,y)) ∨
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((k,y),(i,z)) ∨
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((j,z),(k,x)) ∨
    (((a,u),(b,v)) : Sites (L+1) × Sites (L+1)) = ((k,x),(j,z)) := by
  have hcross := two_axis_crossover L i j k x y z hij hki hkj hz
  have hk₁ : pairVector (L+1) ((i,x),(j,y)) = pairVector (L+1) ((i,z),(k,y)) := hcross.1
  have hk₂ : pairVector (L+1) ((i,x),(j,y)) = pairVector (L+1) ((j,z),(k,x)) := hcross.2
  constructor
  · intro he
    have hab : a≠b := by
      intro h
      subst b
      apply two_heads_probe_nonzero L i j a x y hij hxy
      change tensorCoefficient (L+1) (i,x) + tensorCoefficient (L+1) (j,y) =
        tensorCoefficient (L+1) (a,u) + tensorCoefficient (L+1) (a,v) at he
      rw [he,two_heads_probe,if_pos rfl,if_pos rfl,zero_add]
    rcases distinct_head_choices i j k a b hij hki hkj hab with
      ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b
    · obtain ⟨hu,hv⟩ := mixed_head_pair_same_slots L i j x y u v hij he
      subst u; subst v
      exact Or.inl rfl
    · obtain ⟨hv,hu⟩ := mixed_head_pair_same_slots L i j x y v u hij
        (he.trans (pair_vector_swap (L+1) (i,v) (j,u)))
      subst u; subst v
      exact Or.inr (Or.inl rfl)
    · obtain ⟨hu,hv⟩ := mixed_head_pair_same_slots L i k z y u v hki.symm (hk₁.symm.trans he)
      subst u; subst v
      exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨hv,hu⟩ := mixed_head_pair_same_slots L i k z y v u hki.symm
        (hk₁.symm.trans (he.trans (pair_vector_swap (L+1) (i,v) (k,u))))
      subst u; subst v
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · obtain ⟨hu,hv⟩ := mixed_head_pair_same_slots L j k z x u v hkj.symm (hk₂.symm.trans he)
      subst u; subst v
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · obtain ⟨hv,hu⟩ := mixed_head_pair_same_slots L j k z x v u hkj.symm
        (hk₂.symm.trans (he.trans (pair_vector_swap (L+1) (j,v) (k,u))))
      subst u; subst v
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · intro h
    rcases h with h|h|h|h|h|h
    · exact congrArg (pairVector (L+1)) h.symm
    · exact (pair_vector_swap (L+1) (j,y) (i,x)).trans
        (congrArg (pairVector (L+1)) h.symm)
    · exact hk₁.trans (congrArg (pairVector (L+1)) h.symm)
    · exact (hk₁.trans (pair_vector_swap (L+1) (k,y) (i,z))).trans
        (congrArg (pairVector (L+1)) h.symm)
    · exact hk₂.trans (congrArg (pairVector (L+1)) h.symm)
    · exact (hk₂.trans (pair_vector_swap (L+1) (k,x) (j,z))).trans
        (congrArg (pairVector (L+1)) h.symm)

end Nightfall.GEv6.TensorAxis
