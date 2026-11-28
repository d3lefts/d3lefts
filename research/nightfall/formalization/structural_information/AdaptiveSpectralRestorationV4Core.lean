import AdaptiveSpectralRestorationWeighted

/-! New ASR v4.1 endpoints. The v3 objects are imported, not changed. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 15000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supported_inter (D : Submodule K (Word ι)) (A B : Finset ι) :
    supported D (A∩B)=supported D A ⊓ supported D B := by
  ext v
  constructor
  · intro hv
    exact ⟨supported_mono D Finset.inter_subset_left hv,
      supported_mono D Finset.inter_subset_right hv⟩
  · intro hv
    refine ⟨hv.1.1,?_⟩
    intro i hi
    by_cases ha : i∈A
    · exact hv.2.2 i (fun hb => hi (Finset.mem_inter.mpr ⟨ha,hb⟩))
    · exact hv.1.2 i ha

theorem dualRank_supermodular (D : Submodule K (Word ι)) (A B : Finset ι) :
    dualRank D A+dualRank D B ≤ dualRank D (A∩B)+dualRank D (A∪B) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (supported D A) (supported D B)
  have hs : supported D A ⊔ supported D B ≤ supported D (A∪B) :=
    sup_le (supported_mono D Finset.subset_union_left) (supported_mono D Finset.subset_union_right)
  have hm := Submodule.finrank_mono hs
  rw [← supported_inter] at h
  unfold dualRank
  omega

/-- Exact residual rank identity, using the actual map and its kernel. -/
theorem projected_rank_identity (D : Submodule K (Word ι)) (A B : Finset ι)
    (hAB : Disjoint A B) :
    dualRank (residual D A) B + dualRank D A = dualRank D (A∪B) := by
  classical
  let U := supported D (A∪B)
  let V := supported (residual D A) B
  let F : U →ₗ[K] V :=
    { toFun := fun v => ⟨eraseRead A v.val,⟨Submodule.mem_map.mpr ⟨v.val,v.property.1,rfl⟩,
        fun i hi => by
          by_cases ha : i∈A
          · simp [eraseRead_apply,ha]
          · rw [eraseRead_apply,if_neg ha]
            exact v.property.2 i (by simp [ha,hi])⟩⟩
      map_add' := by intro x y; apply Subtype.ext; exact (eraseRead A).map_add x.val y.val
      map_smul' := by intro c x; apply Subtype.ext; exact (eraseRead A).map_smul c x.val }
  have hsurj : Function.Surjective F := by
    intro v
    have hs : support v.val ⊆ A∪B := by
      intro i hi
      by_contra hn
      exact (mem_support _ _).mp hi (v.property.2 i (fun hb => hn (Finset.mem_union_right _ hb)))
    obtain ⟨u,hu,he⟩ := lift_residual (D:=D) (A:=A) (B:=A∪B)
      Finset.subset_union_left v.property.1 hs
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  let G : supported D A →ₗ[K] LinearMap.ker F :=
    { toFun := fun v => ⟨⟨v.val,supported_mono D Finset.subset_union_left v.property⟩,by
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        ext i
        change eraseRead A v.val i=0
        by_cases hi : i∈A <;> simp [eraseRead_apply,hi,v.property.2]⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hGin : Function.Injective G := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : LinearMap.ker F => z.val.val) h)
  have hGsurj : Function.Surjective G := by
    intro v
    have hz := LinearMap.mem_ker.mp v.property
    have hzero : ∀ i, i∉A → v.val.val i=0 := by
      intro i hi
      have hh := congrFun (congrArg Subtype.val hz) i
      change eraseRead A v.val.val i=0 at hh
      simpa [eraseRead_apply,hi] using hh
    refine ⟨⟨v.val.val,⟨v.val.property.1,hzero⟩⟩,?_⟩
    rfl
  have hker := le_antisymm (G.finrank_le_finrank_of_surjective hGsurj)
    (G.finrank_le_finrank_of_injective hGin)
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,hker] at hr
  simpa [dualRank,U,V] using hr

noncomputable def surplus (D : Submodule K (Word ι)) (L : ℝ) (A : Finset ι) : ℝ :=
  L*(dualRank D A:ℝ)-A.card

def CoreMax (D : Submodule K (Word ι)) (L : ℝ) (A : Finset ι) : Prop :=
  ∀ B : Finset ι, surplus D L B ≤ surplus D L A

theorem surplus_supermodular (D : Submodule K (Word ι)) (L : ℝ) (hL : 0≤L)
    (A B : Finset ι) : surplus D L A+surplus D L B ≤
      surplus D L (A∩B)+surplus D L (A∪B) := by
  have hr : (dualRank D A:ℝ)+dualRank D B ≤
      (dualRank D (A∩B):ℝ)+dualRank D (A∪B) := by
    exact_mod_cast dualRank_supermodular D A B
  have hc : ((A∪B).card:ℝ)+(A∩B).card = (A.card:ℝ)+B.card := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  unfold surplus
  linarith [mul_le_mul_of_nonneg_left hr hL]

def DensityFeasible (D : Submodule K (Word ι)) (L : ℝ) (S : Finset ι) : Prop :=
  ∀ B : Finset ι, Disjoint S B → (dualRank (residual D S) B:ℝ) ≤ (B.card:ℝ)/L

theorem feasible_iff_no_increment (D : Submodule K (Word ι)) (L : ℝ) (hL : 0<L)
    (S : Finset ι) : DensityFeasible D L S ↔ ∀ B : Finset ι, S⊆B →
      surplus D L B ≤ surplus D L S := by
  classical
  constructor
  · intro h B hSB
    have hdis : Disjoint S (B\S) := Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)
    have hr := projected_rank_identity D S (B\S) hdis
    have hu : S ∪ (B\S)=B := by
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (hi|hi)
        · exact hSB hi
        · exact hi.1
      · intro hi
        by_cases hs : i∈S
        · exact Or.inl hs
        · exact Or.inr ⟨hi,hs⟩
    rw [hu] at hr
    have hr' : (dualRank (residual D S) (B\S):ℝ)+dualRank D S = dualRank D B := by exact_mod_cast hr
    have hc := Finset.card_sdiff_of_subset hSB
    have hcs : ((B\S).card:ℝ)+(S.card:ℝ)=B.card := by
      exact_mod_cast (show (B\S).card+S.card=B.card by rw [hc]; exact Nat.sub_add_cancel (Finset.card_le_card hSB))
    have hh := (le_div_iff₀ hL).mp (h _ hdis)
    unfold surplus
    nlinarith
  · intro h B hb
    have hh := h (S∪B) Finset.subset_union_left
    have hr : (dualRank (residual D S) B:ℝ)+dualRank D S=dualRank D (S∪B) := by
      exact_mod_cast projected_rank_identity D S B hb
    have hc : ((S∪B).card:ℝ)=(S.card:ℝ)+B.card := by
      exact_mod_cast Finset.card_union_of_disjoint hb
    unfold surplus at hh
    apply (le_div_iff₀ hL).mpr
    nlinarith

theorem least_density_core (D : Submodule K (Word ι)) (L : ℝ) (hL : 0<L) :
    ∃ S : Finset ι, CoreMax D L S ∧ DensityFeasible D L S ∧
      ∀ B : Finset ι, DensityFeasible D L B → S⊆B := by
  classical
  obtain ⟨M,_,hM⟩ := Finset.exists_max_image (univ : Finset (Finset ι))
    (surplus D L) Finset.univ_nonempty
  have hm : CoreMax D L M := fun B => hM B (Finset.mem_univ B)
  let F := (univ : Finset (Finset ι)).filter (CoreMax D L)
  have hF : F.Nonempty := ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hs : CoreMax D L S := (Finset.mem_filter.mp hS).2
  have hf := (feasible_iff_no_increment D L hL S).2 (fun B _ => hs B)
  refine ⟨S,hs,hf,?_⟩
  intro B hb
  have hinc := (feasible_iff_no_increment D L hL B).1 hb (S∪B) Finset.subset_union_right
  have hsuper := surplus_supermodular D L hL.le S B
  have hI : CoreMax D L (S∩B) := by
    intro A
    linarith [hs A]
  have hmem : S∩B∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩
  have hcard := hmin (S∩B) hmem
  have he : S∩B=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard
  exact he ▸ Finset.inter_subset_right

noncomputable def leastCore (D : Submodule K (Word ι)) (L : ℝ) (hL : 0<L) : Finset ι :=
  Classical.choose (least_density_core D L hL)

theorem leastCore_spec (D : Submodule K (Word ι)) (L : ℝ) (hL : 0<L) :
    CoreMax D L (leastCore D L hL) ∧ DensityFeasible D L (leastCore D L hL) ∧
      ∀ B, DensityFeasible D L B → leastCore D L hL⊆B :=
  Classical.choose_spec (least_density_core D L hL)

theorem leastCore_nested (D : Submodule K (Word ι)) (L₁ L₂ : ℝ)
    (h₁ : 0<L₁) (h₂ : 0<L₂) (hle : L₁≤L₂) :
    leastCore D L₁ h₁ ⊆ leastCore D L₂ h₂ := by
  apply (leastCore_spec D L₁ h₁).2.2
  intro B hb
  exact ((leastCore_spec D L₂ h₂).2.1 B hb).trans
    (div_le_div_of_nonneg_left (by positivity) h₁ hle)

noncomputable def generalizedWeight (D : Submodule K (Word ι)) (j : ℕ) : ℕ :=
  if h : ∃ k : ℕ, ∃ A : Finset ι, j≤dualRank D A ∧ A.card=k then Nat.find h
  else Fintype.card ι+1

theorem generalizedWeight_spec (D : Submodule K (Word ι)) (j : ℕ)
    (hj : j≤dualRank D univ) :
    (∃ A : Finset ι, j≤dualRank D A ∧ A.card=generalizedWeight D j) ∧
    ∀ A : Finset ι, j≤dualRank D A → generalizedWeight D j≤A.card := by
  have h : ∃ k : ℕ, ∃ A : Finset ι, j≤dualRank D A ∧ A.card=k :=
    ⟨_,univ,hj,rfl⟩
  rw [generalizedWeight,dif_pos h]
  exact ⟨Nat.find_spec h,fun A ha => Nat.find_min' h ⟨A,ha,rfl⟩⟩

theorem core_generalized_weight (D : Submodule K (Word ι)) (L : ℝ) (hL : 0<L) :
    let S := leastCore D L hL
    let j := dualRank D S
    S.card=generalizedWeight D j ∧
    (∀ k≤dualRank D univ, L*(k:ℝ)-generalizedWeight D k≤L*(j:ℝ)-generalizedWeight D j) ∧
    ∀ k≤dualRank D univ, L*(k:ℝ)-generalizedWeight D k=L*(j:ℝ)-generalizedWeight D j →
      S.card≤generalizedWeight D k := by
  classical
  let S := leastCore D L hL
  let j := dualRank D S
  have hs := leastCore_spec D L hL
  have hj : j≤dualRank D univ := dualRank_mono D (Finset.subset_univ _)
  obtain ⟨A,ha,hA⟩ := (generalizedWeight_spec D j hj).1
  have hmin := (generalizedWeight_spec D j hj).2 S (le_refl _)
  have hmax := hs.1 A
  have hr : (j:ℝ)≤dualRank D A := by exact_mod_cast ha
  have hminR : (generalizedWeight D j:ℝ)≤S.card := by exact_mod_cast hmin
  have hcard : S.card=generalizedWeight D j := by
    have hcardR : (A.card:ℝ)=(generalizedWeight D j:ℝ) := by exact_mod_cast hA
    change surplus D L A≤ surplus D L S at hmax
    unfold surplus at hmax
    change L*(dualRank D A:ℝ)-A.card≤L*(j:ℝ)-S.card at hmax
    have hh := mul_le_mul_of_nonneg_left hr hL.le
    have he : (S.card:ℝ)=(generalizedWeight D j:ℝ) := by linarith
    exact_mod_cast he
  refine ⟨hcard,?_,?_⟩
  · intro k hk
    obtain ⟨B,hB,hcardB⟩ := (generalizedWeight_spec D k hk).1
    have h := hs.1 B
    unfold surplus at h
    change L*(dualRank D B:ℝ)-B.card≤L*(j:ℝ)-S.card at h
    rw [hcardB,hcard] at h
    have hkR : (k:ℝ)≤dualRank D B := by exact_mod_cast hB
    linarith [mul_le_mul_of_nonneg_left hkR hL.le]
  · intro k hk he
    obtain ⟨B,hB,hcardB⟩ := (generalizedWeight_spec D k hk).1
    have hkR : (k:ℝ)≤dualRank D B := by exact_mod_cast hB
    have hmaxB : CoreMax D L B := by
      intro X
      have h := hs.1 X
      change surplus D L X≤ surplus D L S at h
      have hS : surplus D L S=L*(j:ℝ)-generalizedWeight D j := by
        unfold surplus
        change L*(j:ℝ)-(S.card:ℝ)=_
        rw [hcard]
      have hB' : L*(k:ℝ)-generalizedWeight D k≤ surplus D L B := by
        unfold surplus
        rw [hcardB]
        linarith [mul_le_mul_of_nonneg_left hkR hL.le]
      exact h.trans (by rw [hS,← he]; exact hB')
    have hfeas := (feasible_iff_no_increment D L hL B).2 (fun X _ => hmaxB X)
    rw [← hcardB]
    exact Finset.card_le_card (hs.2.2 B hfeas)

theorem enlarge_to_card (A : Finset ι) (k : ℕ) (ha : A.card≤k)
    (hk : k≤Fintype.card ι) :
    ∃ B : Finset ι, A⊆B ∧ B.card=k := by
  classical
  have h : k-A.card ≤ ((univ : Finset ι)\A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ]
    omega
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq h
  have hd : Disjoint A J := Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (hJ hj)).2 hi)
  refine ⟨A∪J,Finset.subset_union_left,?_⟩
  rw [Finset.card_union_of_disjoint hd,hcard]
  omega

/-- The two finite feasible profiles have exactly the same upper bounds,
equivalently the two maxima in (12) are equal. -/
theorem rank_profile_envelope (D : Submodule K (Word ι)) (c : ℝ) (hc : 0≤c)
    (t q : ℕ) :
    (∀ A : Finset ι, (A.card:ℝ)-c*dualRank D A≤t → A.card≤q) ↔
      ∀ j≤dualRank D univ, (generalizedWeight D j:ℝ)≤(t:ℝ)+c*j →
        min (Fintype.card ι) ⌊(t:ℝ)+c*j⌋₊≤q := by
  classical
  constructor
  · intro h j hj hweight
    obtain ⟨A,ha,hA⟩ := (generalizedWeight_spec D j hj).1
    let k := min (Fintype.card ι) ⌊(t:ℝ)+c*j⌋₊
    have hnon : 0≤(t:ℝ)+c*j := by positivity
    have hfloor : A.card≤⌊(t:ℝ)+c*j⌋₊ := by
      apply Nat.le_floor
      simpa [hA] using hweight
    obtain ⟨B,hAB,hB⟩ := enlarge_to_card A k
      (le_min (Finset.card_le_univ _) hfloor) (min_le_left _ _)
    have hkfloor : (k:ℝ) ≤ (⌊(t:ℝ)+c*j⌋₊:ℕ) := by
      exact_mod_cast (show k≤⌊(t:ℝ)+c*j⌋₊ from min_le_right _ _)
    have hkr : (k:ℝ)≤(t:ℝ)+c*j := hkfloor.trans (Nat.floor_le hnon)
    have hr : (j:ℝ)≤dualRank D B := by exact_mod_cast ha.trans (dualRank_mono D hAB)
    have hfeas : (B.card:ℝ)-c*dualRank D B≤t := by
      rw [hB]
      linarith [mul_le_mul_of_nonneg_left hr hc]
    change k≤q
    rw [← hB]
    exact h B hfeas
  · intro h A hfeas
    let j := dualRank D A
    have hj : j≤dualRank D univ := dualRank_mono D (Finset.subset_univ _)
    have hw : (generalizedWeight D j:ℝ)≤A.card := by
      exact_mod_cast (generalizedWeight_spec D j hj).2 A (le_refl _)
    have hbound : (A.card:ℝ)≤(t:ℝ)+c*j := by dsimp [j]; linarith
    have hfloor : A.card≤⌊(t:ℝ)+c*j⌋₊ := Nat.le_floor hbound
    exact (le_min (Finset.card_le_univ _) hfloor).trans (h j hj (hw.trans hbound))

set_option pp.fullNames true
#print axioms projected_rank_identity
#print axioms least_density_core
#print axioms leastCore_nested
#print axioms core_generalized_weight
#print axioms rank_profile_envelope
end Nightfall.AdaptiveSpectralRestoration
