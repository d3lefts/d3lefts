import GECompressedCenter

/-! §8.1: adjoint closure of the actual compressed local generators and
the generated algebra, using its existing block-algebra identification. -/
namespace Nightfall.GEv6.CompressedCenter
open Finset Nightfall.GEv6.SupportCommon

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {Ω : Finset (∀ i, A i)} {k : ℕ}

theorem localOp_conjTranspose (S : Finset ι)
    (L : Matrix (∀ i : S, A i) (∀ i : S, A i) ℂ) :
    (localOp S L).conjTranspose = localOp S L.conjTranspose := by
  ext u v
  change star (localOp S L v u) = localOp S L.conjTranspose u v
  have hiff : (∀ i, i ∉ S → v i = u i) ↔ (∀ i, i ∉ S → u i = v i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h : ∀ i, i ∉ S → u i = v i
  · have hv : ∀ i, i ∉ S → v i = u i := hiff.mpr h
    unfold localOp
    rw [if_pos hv, if_pos h]
    rfl
  · have hv : ¬ (∀ i, i ∉ S → v i = u i) := fun hh => h (hiff.mp hh)
    unfold localOp
    rw [if_neg hv, if_neg h, star_zero]

theorem compress_conjTranspose (M : Matrix (∀ i, A i) (∀ i, A i) ℂ) :
    (compress Ω M).conjTranspose = compress Ω M.conjTranspose := by
  rfl

theorem gens_conjTranspose_closed {M : Matrix (Pt Ω) (Pt Ω) ℂ}
    (hM : M ∈ gens Ω k) : M.conjTranspose ∈ gens Ω k := by
  obtain ⟨S,L,hS,rfl⟩ := hM
  exact ⟨S,L.conjTranspose,hS,by rw [compress_conjTranspose,localOp_conjTranspose]⟩

theorem block_conjTranspose_closed {M : Matrix (Pt Ω) (Pt Ω) ℂ}
    (hM : IsBlock Ω k M) : IsBlock Ω k M.conjTranspose := by
  intro a b hab
  have hba : ¬ Reach Ω k b a := fun h => hab (reach_symm h)
  simp [Matrix.conjTranspose_apply, hM b a hba]

theorem genAlg_conjTranspose_closed (hk : 1 ≤ k)
    {M : Matrix (Pt Ω) (Pt Ω) ℂ} (hM : M ∈ genAlg Ω k) :
    M.conjTranspose ∈ genAlg Ω k := by
  rw [genAlg_eq_block hk] at hM ⊢
  exact block_conjTranspose_closed hM

end Nightfall.GEv6.CompressedCenter
