import AdaptiveSpectralRestorationV4Core

/-! The column-rank identity uses the actual generator rows and restricted
linear column map. No matroid rank identity is assumed. -/
set_option maxHeartbeats 12000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset Classical
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem supported_top_card (A : Finset ι) :
    Module.finrank K (supported (⊤ : Submodule K (Word ι)) A)=A.card := by
  classical
  let F : supported (⊤ : Submodule K (Word ι)) A →ₗ[K] (↥A → K) :=
    { toFun := fun v i => v.val i.val
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have hin : Function.Injective F := by
    intro v w h
    apply Subtype.ext
    ext i
    by_cases hi : i∈A
    · exact congrFun h ⟨i,hi⟩
    · rw [v.property.2 i hi,w.property.2 i hi]
  have hsurj : Function.Surjective F := by
    intro w
    let v : Word ι := fun i => if hi : i∈A then w ⟨i,hi⟩ else 0
    have hv : v ∈ supported (⊤ : Submodule K (Word ι)) A :=
      ⟨Submodule.mem_top,fun i hi => by simp [v,hi]⟩
    refine ⟨⟨v,hv⟩,?_⟩
    funext i
    change v i.val=w i
    simp [v,i.property]
  have h := le_antisymm (F.finrank_le_finrank_of_injective hin)
    (F.finrank_le_finrank_of_surjective hsurj)
  simpa [Module.finrank_pi] using h

theorem supported_rank_le_card (D : Submodule K (Word ι)) (A : Finset ι) :
    dualRank D A≤A.card := by
  have h : supported D A ≤ supported (⊤ : Submodule K (Word ι)) A :=
    fun v hv => ⟨Submodule.mem_top,hv.2⟩
  have hh := Submodule.finrank_mono h
  rw [supported_top_card] at hh
  exact hh

def generatorColumnMap (rows : κ → Word ι) (A : Finset ι) :
    supported (⊤ : Submodule K (Word ι)) A →ₗ[K] (κ → K) where
  toFun := fun v j => dot (rows j) v.val
  map_add' := by
    intro v w
    ext j
    exact dot_add_right (rows j) v.val w.val
  map_smul' := by
    intro c v
    ext j
    change dot (rows j) (c • v.val)=c*dot (rows j) v.val
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Pi.smul_apply,smul_eq_mul]
    ring

theorem generator_kernel_iff (C : Submodule K (Word ι)) (rows : κ → Word ι)
    (hC : C=Submodule.span K (Set.range rows)) (v : Word ι) :
    (∀ j,dot (rows j) v=0) ↔ v∈annihilator C := by
  constructor
  · intro h
    let F : Word ι →ₗ[K] K :=
      { toFun := fun w => dot w v
        map_add' := fun w z => dot_add_left w z v
        map_smul' := fun c w => dot_smul_left c w v }
    have hs : C≤LinearMap.ker F := by
      rw [hC,Submodule.span_le]
      rintro w ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (h j)
    intro w hw
    exact LinearMap.mem_ker.mp (hs hw)
  · intro h j
    exact h (rows j) (by rw [hC]; exact Submodule.subset_span ⟨j,rfl⟩)

/-- r_D(A)+rank(G_A)=|A| for the actual generator column map. -/
theorem generator_matroid_nullity (C : Submodule K (Word ι)) (rows : κ → Word ι)
    (hC : C=Submodule.span K (Set.range rows)) (A : Finset ι) :
    dualRank (annihilator C) A+
      Module.finrank K (LinearMap.range (generatorColumnMap rows A))=A.card := by
  classical
  let F := generatorColumnMap rows A
  let G : supported (annihilator C) A →ₗ[K] LinearMap.ker F :=
    { toFun := fun v => ⟨⟨v.val,⟨Submodule.mem_top,v.property.2⟩⟩,by
        apply LinearMap.mem_ker.mpr
        ext j
        exact (generator_kernel_iff C rows hC v.val).2 v.property.1 j⟩
      map_add' := by intro v w; rfl
      map_smul' := by intro c v; rfl }
  have hin : Function.Injective G := by
    intro v w h
    exact Subtype.ext (congrArg (fun z : LinearMap.ker F => z.val.val) h)
  have hs : Function.Surjective G := by
    intro w
    have hz := LinearMap.mem_ker.mp w.property
    have hc : w.val.val∈annihilator C := (generator_kernel_iff C rows hC w.val.val).1 (by
      intro j
      exact congrFun hz j)
    refine ⟨⟨w.val.val,⟨hc,w.val.property.2⟩⟩,?_⟩
    rfl
  have hker := le_antisymm (G.finrank_le_finrank_of_injective hin)
    (G.finrank_le_finrank_of_surjective hs)
  have hr := F.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range F)+Module.finrank K (LinearMap.ker F)=
    Module.finrank K (supported (⊤ : Submodule K (Word ι)) A) at hr
  rw [supported_top_card] at hr
  unfold dualRank
  change Module.finrank K (supported (annihilator C) A)+Module.finrank K (LinearMap.range F)=A.card
  omega

theorem matroid_surplus_identity (C : Submodule K (Word ι)) (rows : κ → Word ι)
    (hC : C=Submodule.span K (Set.range rows)) (L : ℝ) (A : Finset ι) :
    surplus (annihilator C) L A=(L-1)*(A.card:ℝ)-
      L*(Module.finrank K (LinearMap.range (generatorColumnMap rows A)):ℝ) := by
  have h := generator_matroid_nullity C rows hC A
  have hr : (dualRank (annihilator C) A:ℝ)+
      (Module.finrank K (LinearMap.range (generatorColumnMap rows A)):ℝ)=A.card := by exact_mod_cast h
  unfold surplus
  have he : (A.card:ℝ) = (dualRank (annihilator C) A:ℝ)+(Module.finrank K (LinearMap.range (generatorColumnMap rows A)):ℝ) := hr.symm
  rw [he]
  ring

set_option pp.fullNames true
#print axioms supported_top_card
#print axioms supported_rank_le_card
#print axioms generator_matroid_nullity
#print axioms matroid_surplus_identity
end Nightfall.AdaptiveSpectralRestoration
