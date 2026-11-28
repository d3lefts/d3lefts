import Mathlib

/-! The concrete binary dual-code repair algebra for Adaptive Spectral Restoration.
Coordinates remain in the original finite type; residual words are zeroed at
queried positions. Rank gain is proved by an explicit linear injection. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
abbrev K := ZMod 2
abbrev Word (ι : Type*) := ι → K
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def support (v : Word ι) : Finset ι := univ.filter (fun i => v i ≠ 0)

theorem mem_support (v : Word ι) (i : ι) : i ∈ support v ↔ v i ≠ 0 := by
  simp [support]

def supported (D : Submodule K (Word ι)) (A : Finset ι) : Submodule K (Word ι) where
  carrier := {v | v ∈ D ∧ ∀ i, i ∉ A → v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨D.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi,hb.2 i hi]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨D.smul_mem c ha.1,fun i hi => by simp [ha.2 i hi]⟩

theorem mem_supported {D : Submodule K (Word ι)} {A : Finset ι} {v : Word ι} :
    v ∈ supported D A ↔ v ∈ D ∧ ∀ i, i ∉ A → v i = 0 := Iff.rfl

def eraseRead (A : Finset ι) : Word ι →ₗ[K] Word ι where
  toFun := fun v i => if i ∈ A then 0 else v i
  map_add' := by intro a b; ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' := by intro c a; ext i; by_cases h : i ∈ A <;> simp [h]

theorem eraseRead_apply (A : Finset ι) (v : Word ι) (i : ι) :
    eraseRead A v i = if i ∈ A then 0 else v i := rfl

def residual (D : Submodule K (Word ι)) (A : Finset ι) : Submodule K (Word ι) :=
  D.map (eraseRead A)

noncomputable def dualRank (D : Submodule K (Word ι)) (A : Finset ι) : ℕ :=
  Module.finrank K (supported D A)

theorem supported_mono (D : Submodule K (Word ι)) {A B : Finset ι} (h : A ⊆ B) :
    supported D A ≤ supported D B := by
  intro v hv
  exact ⟨hv.1, fun i hi => hv.2 i (fun ha => hi (h ha))⟩

theorem dualRank_mono (D : Submodule K (Word ι)) {A B : Finset ι} (h : A ⊆ B) :
    dualRank D A ≤ dualRank D B :=
  Submodule.finrank_mono (supported_mono D h)

theorem dualRank_empty (D : Submodule K (Word ι)) : dualRank D ∅ = 0 := by
  have h : supported D ∅ = ⊥ := by
    apply le_antisymm
    · intro v hv
      rw [Submodule.mem_bot]
      ext i
      exact hv.2 i (by simp)
    · exact bot_le
  simp [dualRank,h]

theorem residual_zero_read {D : Submodule K (Word ι)} {A : Finset ι}
    {w : Word ι} (hw : w ∈ residual D A) (i : ι) (hi : i ∈ A) : w i = 0 := by
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
  simp [eraseRead_apply,hi]

/-- Every residual word lifts to a dual word supported in the old read
set together with its residual support. -/
theorem lift_residual {D : Submodule K (Word ι)} {A B : Finset ι}
    (hAB : A ⊆ B) {w : Word ι} (hw : w ∈ residual D A)
    (hs : support w ⊆ B) :
    ∃ v ∈ supported D B, eraseRead A v = w := by
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp hw
  refine ⟨v,⟨hv,?_⟩,he⟩
  intro i hi
  have ha : i ∉ A := fun h => hi (hAB h)
  have hwi : w i = 0 := by
    by_contra hn
    exact hi (hs ((mem_support w i).2 hn))
  have hvw := congrFun he i
  simpa [eraseRead_apply,ha,hwi] using hvw

/-- An independent private-coordinate family of lifts contributes its full
dimension modulo the already supported dual space. -/
noncomputable def liftFamily {κ : Type*} [Fintype κ]
    (D : Submodule K (Word ι)) (A B : Finset ι) (hAB : A ⊆ B)
    (v : κ → Word ι) (hv : ∀ j, v j ∈ supported D B) :
    (supported D A × (κ → K)) →ₗ[K] supported D B where
  toFun := fun x => ⟨(x.1 : Word ι) + ∑ j, x.2 j • v j,
    (supported D B).add_mem (supported_mono D hAB x.1.property)
      ((supported D B).sum_mem fun j _ => (supported D B).smul_mem _ (hv j))⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro a x
    apply Subtype.ext
    simp only [Prod.fst_smul,Prod.snd_smul,Submodule.coe_smul,Pi.smul_apply,smul_add,Finset.smul_sum,smul_smul]

theorem rank_gain {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Submodule K (Word ι)) (A B : Finset ι) (hAB : A ⊆ B)
    (v : κ → Word ι) (hv : ∀ j, v j ∈ supported D B)
    (p : κ → ι) (hp : ∀ j, p j ∉ A)
    (hprivate : ∀ j k, v j (p k) = if j=k then 1 else 0) :
    dualRank D A + Fintype.card κ ≤ dualRank D B := by
  classical
  let F := liftFamily D A B hAB v hv
  have hf : Function.Injective F := by
    intro x y hxy
    have hval : (x.1 : Word ι) + ∑ j, x.2 j • v j =
        (y.1 : Word ι) + ∑ j, y.2 j • v j := congrArg Subtype.val hxy
    have heval (z : supported D A × (κ → K)) (k : κ) :
        ((z.1 : Word ι) + ∑ j, z.2 j • v j) (p k) = z.2 k := by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        z.1.property.2 _ (hp k), zero_add, hprivate]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have h2 : x.2 = y.2 := by
      funext k
      have h := congrFun hval (p k)
      rwa [heval x k,heval y k] at h
    rw [h2] at hval
    have h1 : x.1 = y.1 := Subtype.ext (add_right_cancel hval)
    exact Prod.ext h1 h2
  have h := F.finrank_le_finrank_of_injective hf
  simpa [dualRank, Module.finrank_prod, Module.finrank_pi] using h

theorem nonzero_eq_one (a : K) (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> simp_all

/-- First repair rule: a nonzero short residual word pays for its support
by a genuine rank increment of the actual dual code. -/
theorem short_repair (D : Submodule K (Word ι)) (A : Finset ι)
    (w : Word ι) (hw : w ∈ residual D A) (hn : w ≠ 0) :
    ∃ B : Finset ι, A ⊆ B ∧ A ≠ B ∧
      B.card ≤ A.card + (support w).card ∧
      dualRank D A + 1 ≤ dualRank D B := by
  classical
  let B := A ∪ support w
  have hAB : A ⊆ B := Finset.subset_union_left
  have hs : support w ⊆ B := Finset.subset_union_right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi' : w i ≠ 0 := hi
  have hsi : i ∈ support w := (mem_support w i).2 hi'
  have hia : i ∉ A := fun h => hi' (residual_zero_read hw i h)
  obtain ⟨v,hv,he⟩ := lift_residual hAB hw hs
  have hvi : v i = 1 := by
    have h := congrFun he i
    rw [eraseRead_apply,if_neg hia] at h
    rw [h]
    exact nonzero_eq_one _ hi'
  have hr := rank_gain D A B hAB (fun _ : Unit => v) (fun _ => hv)
    (fun _ => i) (fun _ => hia) (by intro j k; cases j; cases k; simp [hvi])
  refine ⟨B,hAB,?_,Finset.card_union_le _ _,?_⟩
  · intro h
    exact hia (h.symm ▸ hs hsi)
  · simpa using hr

def indicator (S : Finset ι) : Word ι := fun i => if i ∈ S then 1 else 0

theorem indicator_injective : Function.Injective (indicator : Finset ι → Word ι) := by
  intro S T h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [indicator]

/-- In the absence of a short nonzero residual word, two distinct
low-weight supports in one spectral fiber cannot intersect. -/
theorem fiber_disjoint (D : Submodule K (Word ι)) (A : Finset ι) (d : ℕ)
    (hshort : ∀ w ∈ residual D A, w ≠ 0 → 2*d-2 < (support w).card)
    (S T : Finset ι) (hS : S.card ≤ d) (hT : T.card ≤ d) (hne : S ≠ T)
    (hrel : indicator S - indicator T ∈ residual D A) :
    Disjoint S T := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hiS hiT
  have hsub : support (indicator S-indicator T) ⊆ S.erase i ∪ T.erase i := by
    intro j hj
    have hn := (mem_support _ _).1 hj
    by_cases hjs : j ∈ S <;> by_cases hjt : j ∈ T
    · exfalso; apply hn; simp [indicator,hjs,hjt]
    · apply Finset.mem_union_left
      exact Finset.mem_erase.mpr ⟨fun h => hjt (h.symm ▸ hiT),hjs⟩
    · apply Finset.mem_union_right
      exact Finset.mem_erase.mpr ⟨fun h => hjs (h.symm ▸ hiS),hjt⟩
    · exfalso; apply hn; simp [indicator,hjs,hjt]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hiS,Finset.card_erase_of_mem hiT] at hcard
  have hnon : indicator S - indicator T ≠ 0 :=
    fun h => hne (indicator_injective (sub_eq_zero.mp h))
  have h := hshort _ hrel hnon
  have hspos := Finset.card_pos.mpr ⟨i,hiS⟩
  have htpos := Finset.card_pos.mpr ⟨i,hiT⟩
  omega

/-- Second repair rule, for an explicit family of disjoint nonempty
supports in one residual spectral fiber. All lifts and their private
coordinates are constructed, not assumed. The union is the actual
queried batch. -/
theorem disjoint_fiber_repair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Submodule K (Word ι)) (A S0 : Finset ι) (S : κ → Finset ι) (d : ℕ)
    (h0 : S0.card ≤ d)
    (hs : ∀ j, (S j).card ≤ d)
    (hne : ∀ j, (S j).Nonempty)
    (hread : ∀ j, Disjoint A (S j))
    (hbase : ∀ j, Disjoint S0 (S j))
    (hpair : ∀ j k, j ≠ k → Disjoint (S j) (S k))
    (hrel : ∀ j, indicator (S j) - indicator S0 ∈ residual D A) :
    ∃ B : Finset ι, A ⊆ B ∧
      B.card ≤ A.card + d*(Fintype.card κ+1) ∧
      dualRank D A + Fintype.card κ ≤ dualRank D B := by
  classical
  let U : Finset ι := univ.biUnion S
  let B := A ∪ (S0 ∪ U)
  have hAB : A ⊆ B := Finset.subset_union_left
  have hS0 : S0 ⊆ B := Finset.subset_union_left.trans Finset.subset_union_right
  have hSj (j : κ) : S j ⊆ B := by
    intro i hi
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  have hsup (j : κ) : support (indicator (S j)-indicator S0) ⊆ B := by
    intro i hi
    have hn := (mem_support _ _).1 hi
    by_cases h1 : i ∈ S j
    · exact hSj j h1
    · by_cases h2 : i ∈ S0
      · exact hS0 h2
      · exfalso; apply hn; simp [indicator,h1,h2]
  choose v hv he using fun j => lift_residual hAB (hrel j) (hsup j)
  choose p hp using hne
  have hpa (j : κ) : p j ∉ A := fun h => Finset.disjoint_left.mp (hread j) h (hp j)
  have hpriv (j k : κ) : v j (p k) = if j=k then 1 else 0 := by
    have h := congrFun (he j) (p k)
    rw [eraseRead_apply,if_neg (hpa k)] at h
    rw [h]
    have hnot : p k ∉ S0 := fun hm => Finset.disjoint_left.mp (hbase k) hm (hp k)
    by_cases hjk : j=k
    · subst j; simp [indicator,hp,hnot]
    · have hnotj : p k ∉ S j := fun hm => Finset.disjoint_left.mp (hpair j k hjk) hm (hp k)
      simp [indicator,hnot,hnotj,hjk]
  have hr := rank_gain D A B hAB v hv p hpa hpriv
  have hU : U.card ≤ Fintype.card κ * d := by
    calc
      U.card ≤ ∑ j : κ, (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => hs j
      _ = _ := by simp
  have hcard := Finset.card_union_le A (S0 ∪ U)
  have hcard2 := Finset.card_union_le S0 U
  refine ⟨B,hAB,?_,hr⟩
  change (A ∪ (S0 ∪ U)).card ≤ _
  rw [Nat.mul_succ]
  linarith [Nat.mul_comm d (Fintype.card κ)]

#print axioms dualRank_mono
#print axioms dualRank_empty
#print axioms lift_residual
#print axioms rank_gain
#print axioms short_repair
#print axioms fiber_disjoint
#print axioms disjoint_fiber_repair
end Nightfall.AdaptiveSpectralRestoration
