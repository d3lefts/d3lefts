import GEBlockGenerator
import GEParallelCost

/-! The normalized parallel-generation optimum, on the same generator
family as Proposition 8.2. Entropy bounds apply to arbitrary nonuniform
latent rows, including rows with a different partition. Achievability
uses uniform cosets of a maximizing parallel subcode. -/
namespace Nightfall.GEv6.ParallelOptimum
open Finset Real
open Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.Parallel
open Nightfall.GEv6.BlockProductSupport
open Classical
noncomputable section

variable {X : Type} [Fintype X]

/-- Jensen on the positive support, rather than the ambient alphabet. -/
theorem entropy_support_le (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) :
    entropy p ≤ Real.log ((univ.filter (fun x => 0 < p x)).card : ℝ) := by
  classical
  let S := univ.filter (fun x => 0 < p x)
  have hz (x : X) (hx : x ∉ S) : p x = 0 := by
    apply le_antisymm _ (hp x)
    exact le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hs : ∑ x ∈ S,p x = 1 := by
    rw [← ht]
    exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hz x hx)
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    norm_num at hs
  have hM : 0 < (S.card:ℝ) := by exact_mod_cast hne.card_pos
  have hH : entropy p = ∑ x ∈ S, negMulLog (p x) := by
    unfold entropy
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    simp [hz x hx]
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => 1/(S.card:ℝ)) (p := p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const,nsmul_eq_mul]; field_simp)
    (fun x _ => hp x)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum,← Finset.mul_sum,hs,mul_one] at hj
  have hval : negMulLog (1/(S.card:ℝ)) = Real.log (S.card:ℝ)/(S.card:ℝ) := by
    unfold negMulLog
    rw [one_div,Real.log_inv]
    ring
  rw [hval,one_div_mul_eq_div] at hj
  rw [hH]
  exact (div_le_div_iff_of_pos_right hM).mp hj

/-- Uniform mass on an arbitrary nonempty finite subset, extended by zero. -/
def unif (S : Finset X) (x : X) : ℝ := if x∈S then 1/(S.card:ℝ) else 0

theorem unif_nonneg (S : Finset X) (x : X) : 0 ≤ unif S x := by
  unfold unif
  split <;> positivity

theorem unif_total (S : Finset X) (hS : S.Nonempty) : ∑ x,unif S x = 1 := by
  unfold unif
  rw [← Finset.sum_filter]
  have he : univ.filter (fun x => x∈S)=S := by ext x; simp
  rw [he,Finset.sum_const,nsmul_eq_mul]
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

theorem unif_entropy (S : Finset X) (hS : S.Nonempty) :
    entropy (unif S)=Real.log (S.card:ℝ) := by
  unfold entropy
  simp_rw [unif,apply_ite negMulLog,negMulLog_zero]
  rw [← Finset.sum_filter]
  have he : univ.filter (fun x => x∈S)=S := by ext x; simp
  rw [he,Finset.sum_const,nsmul_eq_mul]
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold negMulLog
  rw [one_div,Real.log_inv]
  field_simp

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

abbrev Partition := Fin n → Option (Fin n)

def valid (k : ℕ) (blk : Partition (n:=n)) : Prop :=
  ∀ b,(univ.filter (fun i => blk i=b)).card ≤ k

def score (blk : Partition (n:=n)) : ℕ :=
  Module.finrank (ZMod 2) (parSub C blk)

def P (k : ℕ) : ℕ := (univ.filter (valid (n:=n) k)).sup (score C)

theorem score_le_P (k : ℕ) (blk : Partition (n:=n)) (hb : valid k blk) :
    score C blk ≤ P C k := by
  exact Finset.le_sup (f := score C) (mem_filter.mpr ⟨mem_univ _,hb⟩)

theorem singleton_valid (k : ℕ) (hk : 1 ≤ k) : valid (n:=n) k some := by
  intro b
  cases b with
  | none => simp
  | some j =>
    have he : (univ.filter (fun i : Fin n => some i=some j))={j} := by
      ext i; simp
    rw [he,Finset.card_singleton]
    exact hk

theorem P_attained (k : ℕ) (hk : 1 ≤ k) :
    ∃ blk : Partition (n:=n), valid k blk ∧ score C blk=P C k := by
  classical
  let S := univ.filter (valid (n:=n) k)
  have hS : S.Nonempty := ⟨some,mem_filter.mpr ⟨mem_univ _,singleton_valid k hk⟩⟩
  obtain ⟨blk,hblk,hmax⟩ := Finset.exists_max_image S (score C) hS
  refine ⟨blk,(mem_filter.mp hblk).2,le_antisymm (score_le_P C k blk (mem_filter.mp hblk).2) ?_⟩
  apply Finset.sup_le
  exact hmax

theorem P_le_lowSpan (k : ℕ) : P C k ≤ Module.finrank (ZMod 2) (lowSpan C k) := by
  apply Finset.sup_le
  intro blk hb
  exact Submodule.finrank_mono (parSub_le_lowSpan (mem_filter.mp hb).2)

def uniformCode : Word n → ℝ := unif (codeSet C)

theorem code_nonempty : (codeSet C).Nonempty := ⟨0,by simp [codeSet]⟩

theorem uniformCode_entropy :
    entropy (uniformCode C) = (Module.finrank (ZMod 2) C:ℝ)*Real.log 2 := by
  rw [uniformCode,unif_entropy _ (code_nonempty C),card_codeSet_eq_pow]
  push_cast
  rw [Real.log_pow]

/-- Actual arbitrary product rows have bounded conditional entropy. -/
theorem row_entropy_le (k : ℕ) (q : Word n → ℝ) (hq : BlockAllowed k q)
    (hs : ∀ z,0<q z → z∈C) :
    entropy q ≤ (P C k:ℝ)*Real.log 2 := by
  obtain ⟨blk,f,hblk,hf,hloc,he,ht⟩ := hq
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
  exact (entropy_support_le q hp ht).trans (hlog.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast score_le_P C k blk hblk) (Real.log_nonneg (by norm_num))))

theorem generator_cost_lower (k : ℕ) (G : Generator (BlockAllowed k) (uniformCode C)) :
    ((Module.finrank (ZMod 2) C:ℝ)-P C k)*Real.log 2 ≤ G.cost := by
  have hr (t : Fin G.n) : G.w t*entropy (G.Q t) ≤ G.w t*((P C k:ℝ)*Real.log 2) := by
    by_cases hw : G.w t=0
    · simp [hw]
    · apply mul_le_mul_of_nonneg_left _ (G.w_nonneg t)
      apply row_entropy_le C k _ (G.Q_allowed t)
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

def cosetSet (D : Submodule (ZMod 2) (Word n)) (x : Word n) : Finset (Word n) :=
  univ.filter (fun z => z-x∈D)

theorem cosetSet_nonempty (D : Submodule (ZMod 2) (Word n)) (x : Word n) :
    (cosetSet D x).Nonempty := ⟨x,by simp [cosetSet]⟩

theorem cosetSet_card (D : Submodule (ZMod 2) (Word n)) (x : Word n) :
    (cosetSet D x).card=2^Module.finrank (ZMod 2) D := by
  unfold cosetSet
  have he : (univ.filter (fun y : Word n => y-x∈D)).card = (codeSet D).card := by
    apply Finset.card_bij (fun y _ => y-x)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro y _ z _ h
      exact sub_left_injective h
    · intro v hv
      refine ⟨x+v,?_,?_⟩
      · have h : x+v-x=v := by abel
        exact mem_filter.mpr ⟨mem_univ _,by rw [h]; exact (mem_filter.mp hv).2⟩
      · abel
  exact he.trans (card_codeSet_eq_pow D)

def cosetRow (blk : Partition (n:=n)) (x : Word n) : Word n → ℝ :=
  unif (cosetSet (parSub C blk) x)

theorem cosetRow_allowed (k : ℕ) (blk : Partition (n:=n)) (hb : valid k blk)
    (x : Word n) : BlockAllowed k (cosetRow C blk x) := by
  let D := parSub C blk
  let N : ℝ := (cosetSet D x).card
  let f : Option (Fin n) → Word n → ℝ := fun b z =>
    (if b=none then 1/N else 1) * (if mask blk b (z-x)∈C then 1 else 0)
  refine ⟨blk,f,hb,?_,?_,?_,unif_total _ (cosetSet_nonempty D x)⟩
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

theorem cosetRow_entropy (blk : Partition (n:=n)) (x : Word n) :
    entropy (cosetRow C blk x) = (score C blk:ℝ)*Real.log 2 := by
  rw [cosetRow,unif_entropy _ (cosetSet_nonempty _ _),cosetSet_card]
  push_cast
  rw [Real.log_pow]
  rfl

/-- The uniform-code mixture of uniform parallel cosets is exactly the
original uniform law; the latent may redundantly name a coset by any
of its representatives, without paying for that redundant name. -/
theorem coset_mixture (blk : Partition (n:=n)) :
    mixture (uniformCode C) (cosetRow C blk) = uniformCode C := by
  classical
  let D := parSub C blk
  have hD : D≤C := parSub_le
  let N : ℝ := 2^Module.finrank (ZMod 2) D
  have hN : N≠0 := by dsimp [N]; positivity
  funext z
  unfold mixture
  have hrow (x : Word n) : cosetRow C blk x =
      fun y => if y∈cosetSet D x then 1/N else 0 := by
    funext y
    by_cases hy : y∈cosetSet D x
    · unfold cosetRow unif
      rw [if_pos hy,if_pos hy,cosetSet_card]
      push_cast
      rfl
    · unfold cosetRow unif
      rw [if_neg hy,if_neg hy]
  have hw (x : Word n) : uniformCode C x =
      if x∈codeSet C then 1/((codeSet C).card:ℝ) else 0 := by
    by_cases hx : x∈codeSet C <;> simp [uniformCode,unif,hx]
  simp_rw [hrow,hw]
  have he (x : Word n) : z∈cosetSet D x ↔ x∈cosetSet D z := by
    simp only [cosetSet,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      have e : x-z = -(z-x) := by abel
      rw [e]
      exact D.neg_mem h
    · intro h
      have e : z-x = -(x-z) := by abel
      rw [e]
      exact D.neg_mem h
  by_cases hz : z∈codeSet C
  · rw [if_pos hz]
    have hsub : cosetSet D z ⊆ codeSet C := by
      intro x hx
      have hh : x-z∈D := (mem_filter.mp hx).2
      have hxC : x∈C := by
        have e : x=(x-z)+z := by abel
        rw [e]
        exact C.add_mem (hD hh) (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,hxC⟩
    have hterm (x : Word n) :
        (if x∈codeSet C then 1/((codeSet C).card:ℝ) else 0) *
          (if z∈cosetSet D x then 1/N else 0) =
        if x∈cosetSet D z then (1/((codeSet C).card:ℝ))*(1/N) else 0 := by
      by_cases hx : x∈cosetSet D z
      · simp [hx,hsub hx,he x]
      · simp [hx,he x]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hf : univ.filter (fun x => x∈cosetSet D z)=cosetSet D z := by ext x; simp
    rw [hf,Finset.sum_const,nsmul_eq_mul,cosetSet_card,Nat.cast_pow,Nat.cast_ofNat]
    change N*(1/((codeSet C).card:ℝ)*(1/N))=_
    field_simp
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x∈codeSet C
    · have hne : z∉cosetSet D x := by
        intro h
        apply hz
        have hd : z-x∈D := (mem_filter.mp h).2
        have e : z=(z-x)+x := by abel
        exact mem_filter.mpr ⟨mem_univ _,by rw [e]; exact C.add_mem (hD hd) (mem_filter.mp hx).2⟩
      simp [hne]
    · simp [hx]

theorem parallel_optimum (k : ℕ) (hk : 1≤k) :
    blockCost k (uniformCode C) =
      ((Module.finrank (ZMod 2) C:ℝ)-P C k)*Real.log 2 := by
  obtain ⟨blk,hblk,hmax⟩ := P_attained C k hk
  have hQ (x : Word n) := cosetRow_allowed C k blk hblk x
  obtain ⟨G,hG⟩ := finite_generator_of_mixture (BlockAllowed k) (uniformCode C)
    (uniformCode C) (cosetRow C blk) (unif_nonneg _) (unif_total _ (code_nonempty C))
    (fun x => (blockAllowed_prob k _ (hQ x)).1)
    (fun x => (blockAllowed_prob k _ (hQ x)).2) hQ (coset_mixture C blk)
  have hcost : G.cost=((Module.finrank (ZMod 2) C:ℝ)-P C k)*Real.log 2 := by
    rw [hG]
    unfold generatorInfo
    rw [coset_mixture,uniformCode_entropy]
    simp_rw [cosetRow_entropy,hmax]
    rw [← Finset.sum_mul]
    change _ - (∑ x,unif (codeSet C) x)*_ = _
    rw [unif_total _ (code_nonempty C),one_mul]
    ring
  unfold blockCost
  have hleast : IsLeast {v : ℝ | ∃ H : Generator (BlockAllowed k) (uniformCode C),H.cost=v}
      (((Module.finrank (ZMod 2) C:ℝ)-P C k)*Real.log 2) := by
    refine ⟨⟨G,hcost⟩,?_⟩
    rintro v ⟨H,rfl⟩
    exact generator_cost_lower C k H
  exact hleast.csInf_eq

end
end Nightfall.GEv6.ParallelOptimum
