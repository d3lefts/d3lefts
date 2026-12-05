import GEInvariantSimulation

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ}

def wordBit (x : Word n) : Fin n → Bool := fun i => decide (wordSign x i = 1)

theorem wordBit_injective : Function.Injective (wordBit (n := n)) := by
  have hbit (a b : ZMod 2) :
      decide ((sgn a).re = 1) = decide ((sgn b).re = 1) → a = b := by
    fin_cases a <;> fin_cases b <;> norm_num [sgn]
  intro x y he
  funext i
  exact hbit _ _ (congrFun he i)

theorem sign_coset_is_word_coset (C : Submodule (ZMod 2) (Word n)) (x : Word n) :
    cosetOf (WeylRank.ell C) (wordSign x) = (cosetSet C x).image wordBit := by
  have he (c : C) : Xfull (WeylRank.ell C) (wordSign x) (codeEval C c) =
      wordBit (x+c.val) := by
    funext i
    simp only [Xfull,wordBit,sign_shift_coordinate]
  ext z
  constructor
  · intro hz
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hz
    obtain ⟨c,rfl⟩ := (code_eval_bijective C).surjective χ
    rw [he]
    apply mem_image_of_mem
    apply mem_filter.mpr
    exact ⟨mem_univ _, by rw [show x+c.val-x=c.val by abel]; exact c.property⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    let c : C := ⟨y-x,(mem_filter.mp hy).2⟩
    have hx : x+c.val=y := by change x+(y-x)=y; abel
    rw [← hx, ← he]
    exact Xfull_mem_coset _ _ _

theorem encoded_coset_entropy (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    entropy (cosetLaw (WeylRank.ell C) p wordSign) = entropy (sliceMass (cosetSet C) p) := by
  let g := cosetSet C
  let e : Finset (Word n) → Finset (Fin n → Bool) := fun K => K.image wordBit
  let d : Finset (Fin n → Bool) → Finset (Word n) := fun K => univ.filter (fun x => wordBit x ∈ K)
  have hd (K : Finset (Word n)) : d (e K) = K := by
    ext x
    simp [d,e,Finset.mem_image,wordBit_injective.eq_iff]
  have hl : cosetLaw (WeylRank.ell C) p wordSign = sliceMass (e ∘ g) p := by
    funext K
    unfold cosetLaw sliceMass
    apply sum_congr rfl
    intro x _
    rw [sign_coset_is_word_coset]
    change p x * (if e (g x) = K then 1 else 0) = (if e (g x) = K then p x else 0)
    split_ifs <;> simp
  rw [hl, ← slice_compose g e]
  apply le_antisymm (deterministic_entropy_drop e _ (slice_nonneg g p hp))
  have h := deterministic_entropy_drop d (sliceMass e (sliceMass g p))
    (slice_nonneg e _ (slice_nonneg g p hp))
  have he : d ∘ e ∘ g = g := by funext x; exact hd _
  rw [slice_compose e d, slice_compose g (d ∘ e)] at h
  change entropy (sliceMass (d ∘ e ∘ g) p) ≤ _ at h
  rwa [he] at h

end
end Nightfall.GEv6.Mix
