import GEIntersecting
import GEWeylCompositional

/-! The exact tensor rank filtration follows from the general intersecting-code
identity. Once the first nonzero translation is accessible, every dual character
is available at zero translation as well. No approximation to the sumset. -/
namespace Nightfall.GEv6.IntersectingComposition
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.WeylRank
open Nightfall.GEv6.Intersecting
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

def translations (k : ℕ) : Finset C := univ.filter (fun g => wt (g : Word n) ≤ k)

def translationBall (k : ℕ) : ℕ → Finset C
  | 0 => {0}
  | t+1 => ((translationBall k t) ×ˢ translations C k).image (fun p => p.1+p.2)

theorem adm_eq_product (k : ℕ) (hC : IsIntersecting C)
    (hd : ∃ g ∈ C, g ≠ 0 ∧ wt g ≤ k) :
    adm C k = translations C k ×ˢ (univ : Finset (Module.Dual (ZMod 2) C)) := by
  ext a
  simp only [adm,translations,mem_filter,mem_univ,true_and,mem_product,and_true]
  exact admissible_iff_wt hC hd a

theorem sumset_eq_product (k : ℕ) (hC : IsIntersecting C)
    (hd : ∃ g ∈ C, g ≠ 0 ∧ wt g ≤ k) (t : ℕ) :
    sumset C k (t+1) = translationBall C k (t+1) ×ˢ
      (univ : Finset (Module.Dual (ZMod 2) C)) := by
  induction t with
  | zero =>
    ext a
    constructor
    · intro ha
      rw [sumset,Finset.mem_image] at ha
      obtain ⟨⟨b,c⟩,hbc,he⟩ := ha
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      have hb0 : b = (0,0) := by simpa [sumset] using hb
      subst b
      change 0 + c = a at he
      rw [zero_add] at he
      subst a
      rw [adm_eq_product C k hC hd] at hc
      apply Finset.mem_product.mpr
      refine ⟨?_,mem_univ _⟩
      rw [translationBall,Finset.mem_image]
      exact ⟨(0,c.1),Finset.mem_product.mpr
        ⟨by simp [translationBall],(Finset.mem_product.mp hc).1⟩,zero_add _⟩
    · intro ha
      obtain ⟨ha,_⟩ := Finset.mem_product.mp ha
      rw [translationBall,Finset.mem_image] at ha
      obtain ⟨⟨b,c⟩,hbc,he⟩ := ha
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      have hb0 : b = 0 := by simpa [translationBall] using hb
      subst b
      simp only [zero_add] at he
      rw [sumset,Finset.mem_image]
      refine ⟨((0,0),a),Finset.mem_product.mpr ⟨by simp [sumset],?_⟩,zero_add _⟩
      rw [adm_eq_product C k hC hd]
      exact Finset.mem_product.mpr ⟨he ▸ hc,mem_univ _⟩
  | succ t ih =>
    ext a
    constructor
    · intro ha
      rw [sumset,Finset.mem_image] at ha
      obtain ⟨⟨b,c⟩,hbc,he⟩ := ha
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      rw [ih] at hb
      rw [adm_eq_product C k hC hd] at hc
      apply Finset.mem_product.mpr
      refine ⟨?_,mem_univ _⟩
      rw [translationBall,Finset.mem_image]
      exact ⟨(b.1,c.1),Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hb).1,(Finset.mem_product.mp hc).1⟩,
        congrArg Prod.fst he⟩
    · intro ha
      obtain ⟨ha,_⟩ := Finset.mem_product.mp ha
      rw [translationBall,Finset.mem_image] at ha
      obtain ⟨⟨b,c⟩,hbc,he⟩ := ha
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
      rw [sumset,Finset.mem_image]
      refine ⟨((b,0),(c,a.2)),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
      · rw [ih]
        exact Finset.mem_product.mpr ⟨hb,mem_univ _⟩
      · rw [adm_eq_product C k hC hd]
        exact Finset.mem_product.mpr ⟨hc,mem_univ _⟩
      · apply Prod.ext
        · exact he
        · exact zero_add _

theorem composition_rank (k : ℕ) (hC : IsIntersecting C)
    (hd : ∃ g ∈ C, g ≠ 0 ∧ wt g ≤ k) (t : ℕ) :
    Module.finrank ℂ ↥((Submodule.span ℂ (compressedPaulis C k)) ^ (t+1) :
      Submodule ℂ (Matrix C C ℂ)) =
      (translationBall C k (t+1)).card * Fintype.card (Module.Dual (ZMod 2) C) := by
  rw [finrank_pow_span,sumset_eq_product C k hC hd,Finset.card_product,Finset.card_univ]

/-- At minimum distance, the nonzero translations supported in any one
block form a code of dimension at most one: two distinct binary words
of weight d in a block of size d must coincide. -/
theorem blockCode_dim_le_one (d : ℕ)
    (hmin : ∀ g ∈ C, g ≠ 0 → d ≤ wt g)
    {β : Type*} [Fintype β] [DecidableEq β] (blk : Fin n → β)
    (hblk : ∀ b, (univ.filter (fun i => blk i = b)).card ≤ d) (b : β) :
    Module.finrank (ZMod 2) (Nightfall.GEv6.Parallel.blockCode C blk b) ≤ 1 := by
  let D := Nightfall.GEv6.Parallel.blockCode C blk b
  have hfull (g : Word n) (hg : g ∈ D) (hn : g ≠ 0) :
      univ.filter (fun i => g i ≠ 0) = univ.filter (fun i => blk i = b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      exact Finset.mem_filter.mpr ⟨mem_univ _,supp_of_blockCode hg (Finset.mem_filter.mp hi).2⟩
    · exact (hblk b).trans (hmin g (Nightfall.GEv6.Parallel.mem_blockCode.mp hg).1 hn)
  have hunique (g h : Word n) (hg : g ∈ D) (hh : h ∈ D) (hgn : g ≠ 0) (hhn : h ≠ 0) :
      g = h := by
    have he := (hfull g hg hgn).trans (hfull h hh hhn).symm
    funext i
    have hi : g i ≠ 0 ↔ h i ≠ 0 := by
      have e := Finset.ext_iff.mp he i
      simpa using e
    have hb : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a=b := by decide
    exact hb _ _ hi
  by_cases hex : ∃ g ∈ D, g ≠ 0
  · obtain ⟨g,hg,hgn⟩ := hex
    have hle : D ≤ Submodule.span (ZMod 2) {g} := by
      intro h hh
      by_cases hz : h=0
      · rw [hz]; exact Submodule.zero_mem _
      · rw [hunique h g hh hg hz hgn]
        exact Submodule.subset_span (by simp)
    exact (Submodule.finrank_mono hle).trans (by
      rw [finrank_span_singleton hgn])
  · have hbot : D = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      have hz : g=0 := by by_contra hn; exact hex ⟨g,hg,hn⟩
      simpa using hz
    change Module.finrank (ZMod 2) D ≤ 1
    rw [hbot,finrank_bot]
    decide

end
end Nightfall.GEv6.IntersectingComposition
