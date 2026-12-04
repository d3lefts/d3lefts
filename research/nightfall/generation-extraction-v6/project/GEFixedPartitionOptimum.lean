import GEFixedPartitionDTC

namespace Nightfall.GEv6.FixedPartition
open Finset Real Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.BlockProductSupport
open Classical
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (blk : Partition (n:=n))

def FixedRows (p : Word n → ℝ) : Prop :=
  ∃ f : Option (Fin n) → Word n → ℝ,
    (∀ b z, 0 ≤ f b z) ∧ (∀ b z z', (∀ i, blk i = b → z i = z' i) → f b z = f b z') ∧
    (∀ z, p z = ∏ b, f b z) ∧ ∑ z, p z = 1

theorem fixed_row_entropy_le (q : Word n → ℝ) (hq : FixedRows blk q)
    (hs : ∀ z,0<q z → z∈C) :
    entropy q ≤ (score C blk:ℝ)*Real.log 2 := by
  obtain ⟨f,hf,hloc,he,ht⟩ := hq
  have hp : ∀ z,0≤q z := fun z => by rw [he]; exact Finset.prod_nonneg fun b _ => hf b z
  have hcard := parallel_support_bound (C:=C) (blk:=blk) f hf hloc (x:=0)
    (fun z hz => by simpa using hs z (by rwa [he]))
  have hcard' : (univ.filter (fun z => 0<q z)).card ≤ 2^(score C blk) := by
    simpa only [he,score,finrank_parSub] using hcard
  have hpos : 0 < ((univ.filter (fun z => 0<q z)).card:ℝ) := by
    by_contra! h
    have hzero : (univ.filter (fun z => 0<q z)).card = 0 := by exact_mod_cast (le_antisymm h (by positivity))
    have hz (z : Word n) : q z=0 := by
      apply le_antisymm _ (hp z)
      by_contra! hh
      have hn : 0 < (univ.filter (fun z => 0<q z)).card :=
        Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨mem_univ _,hh⟩⟩
      omega
    simp [hz] at ht
  have hlog := Real.log_le_log hpos (show ((univ.filter (fun z => 0<q z)).card:ℝ) ≤
      (2:ℝ)^(score C blk) by exact_mod_cast hcard')
  rw [Real.log_pow] at hlog
  exact (entropy_support_le q hp ht).trans hlog

theorem fixed_generator_lower (G : Generator (FixedRows blk) (uniformCode C)) :
    ((Module.finrank (ZMod 2) C:ℝ)-score C blk)*Real.log 2 ≤ G.cost := by
  have hr (t : Fin G.n) : G.w t*entropy (G.Q t) ≤ G.w t*((score C blk:ℝ)*Real.log 2) := by
    by_cases hw : G.w t=0
    · simp [hw]
    · apply mul_le_mul_of_nonneg_left _ (G.w_nonneg t)
      apply fixed_row_entropy_le C blk _ (G.Q_allowed t)
      intro z hz
      have hp : 0<G.w t := lt_of_le_of_ne (G.w_nonneg t) (Ne.symm hw)
      have hle : G.w t*G.Q t z ≤ ∑ s,G.w s*G.Q s z :=
        Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s z)) (mem_univ t)
      have hout := congrFun G.output z
      change (∑ s,G.w s*G.Q s z) = uniformCode C z at hout
      rw [hout] at hle
      by_contra hn
      have hz0 : uniformCode C z=0 := by simp [uniformCode,unif,codeSet,hn]
      rw [hz0] at hle
      exact (not_lt_of_ge hle) (mul_pos hp hz)
  have hh := Finset.sum_le_sum (fun t (_ : t∈univ) => hr t)
  rw [← Finset.sum_mul,G.w_total,one_mul] at hh
  unfold Generator.cost generatorInfo
  rw [G.output,uniformCode_entropy]
  linarith

theorem fixed_cosetRow_allowed
    (x : Word n) : FixedRows blk (cosetRow C blk x) := by
  let D := parSub C blk
  let N : ℝ := (cosetSet D x).card
  let f : Option (Fin n) → Word n → ℝ := fun b z =>
    (if b=none then 1/N else 1) * (if mask blk b (z-x)∈C then 1 else 0)
  refine ⟨f,?_,?_,?_,unif_total _ (cosetSet_nonempty D x)⟩
  · intro b z
    unfold f
    split_ifs <;> positivity
  · intro b z z' h
    unfold f
    rw [mask_local b h x]
  · intro z
    unfold cosetRow unif
    have hp : (∏ b : Option (Fin n), (if b=none then 1/N else 1))=1/N := by
      rw [Finset.prod_eq_single none]
      · simp
      · intro b _ hb'
        simp [hb']
      · simp
    unfold f
    rw [Finset.prod_mul_distrib,hp,← coset_indicator_factorizes (C := C) (blk := blk) x z]
    by_cases hz : z-x∈D <;> simp [cosetSet,hz,N,D]

theorem fixed_partition_optimum :
    sInf {v : ℝ | ∃ H : Generator (FixedRows blk) (uniformCode C), H.cost = v} =
    entropy (uniformCode C) - ∑ b, blockConditionalEntropy C blk b := by
  rw [fixed_partition_dtc, ← Nat.cast_sum, ← finrank_parSub]
  change _ = ((Module.finrank (ZMod 2) C : ℝ) - score C blk) * Real.log 2
  have hQ (x : Word n) := fixed_cosetRow_allowed C blk x
  obtain ⟨G,hG⟩ := finite_generator_of_mixture (FixedRows blk) (uniformCode C)
    (uniformCode C) (cosetRow C blk) (unif_nonneg _) (unif_total _ (code_nonempty C))
    (fun x => (unif_nonneg _))
    (fun x => (unif_total _ (cosetSet_nonempty _ _))) hQ (coset_mixture C blk)
  have hcost : G.cost=((Module.finrank (ZMod 2) C:ℝ)-score C blk)*Real.log 2 := by
    rw [hG]
    unfold generatorInfo
    rw [coset_mixture,uniformCode_entropy]
    simp_rw [cosetRow_entropy]
    rw [← Finset.sum_mul]
    change _ - (∑ x,unif (codeSet C) x)*_ = _
    rw [unif_total _ (code_nonempty C),one_mul]
    ring
  have hleast : IsLeast {v : ℝ | ∃ H : Generator (FixedRows blk) (uniformCode C),H.cost=v}
      (((Module.finrank (ZMod 2) C:ℝ)-score C blk)*Real.log 2) := by
    refine ⟨⟨G,hcost⟩,?_⟩
    rintro v ⟨H,rfl⟩
    exact fixed_generator_lower C blk H
  exact hleast.csInf_eq

end
end Nightfall.GEv6.FixedPartition
