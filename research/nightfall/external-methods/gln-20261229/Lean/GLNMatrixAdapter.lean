import FullTransfer
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators
open Matrix Kronecker Finset
namespace Nightfall.GLN
open Fourier
noncomputable section

/- These are verbatim mathematical definitions from GLN's Apache-2.0
Ladders/Defs.lean at commit 9924a353b78b2920c20fdf585ae0e302d6206451,
renamed to prevent collisions. -/
def BddMatrix {α β : Type*} (B : ℝ) (T : Matrix α β ℤ) : Prop :=
  ∀ i j, |(T i j : ℝ)| ≤ B

def matrixPair {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

def NearMatrix {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, BddMatrix H ℓ → (∀ f ∈ F, matrixPair ℓ f = 0) → matrixPair ℓ T = 0

/-- GLN's exact matrix-to-Hull equivalence, with renamed definitions. -/
theorem nearMatrix_iff_hull {α β ι R : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [CommRing R]
    (e : ι ≃ α × β) {H : ℝ} {F : Finset (Matrix α β ℤ)} {T : Matrix α β R} :
    NearMatrix H F T ↔
      Fourier.Hull H (F.image fun f i => f (e i).1 (e i).2) fun i => T (e i).1 (e i).2 := by
  classical
  constructor
  · intro hn ℓ hℓ hAnn
    let Mℓ : Matrix α β ℤ := .of fun a b => ℓ (e.symm (a,b))
    have hB : BddMatrix H Mℓ := fun a b => hℓ (e.symm (a,b))
    have hMF : ∀ f ∈ F, matrixPair Mℓ f = 0 := by
      intro f hf
      rw [matrixPair, ← Fintype.sum_prod_type', ← e.sum_comp]
      simpa [Mℓ] using hAnn (fun i => f (e i).1 (e i).2) (Finset.mem_image_of_mem _ hf)
    have hT := hn Mℓ hB hMF
    rw [matrixPair, ← Fintype.sum_prod_type', ← e.sum_comp] at hT
    simpa [Mℓ] using hT
  · intro hn ℓ hℓ hAnn
    let ℓ' : ι → ℤ := fun i => ℓ (e i).1 (e i).2
    have hB : ∀ i, |(ℓ' i : ℝ)| ≤ H := fun i => hℓ _ _
    have hMF : ∀ f ∈ F.image (fun f i => f (e i).1 (e i).2), ∑ i, ℓ' i*f i = 0 := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.1 hf
      have h := hAnn g hg
      rw [matrixPair, ← Fintype.sum_prod_type', ← e.sum_comp] at h
      simpa [ℓ'] using h
    rw [matrixPair, ← Fintype.sum_prod_type', ← e.sum_comp]
    exact hn ℓ' hB hMF

/-- The asymmetric 4/10 theorem in precisely the matrix shape of GLN's
near_kronecker, including the same Kronecker matrix operator. -/
theorem near_kronecker_asymmetric :
    ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^4) F T → NearMatrix (m^10) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  classical
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 hF hF' bF bF' hG hT hT'
  have a := (nearMatrix_iff_hull (.refl _)).1 hT
  have b := (nearMatrix_iff_hull (.refl _)).1 hT'
  refine (nearMatrix_iff_hull (Equiv.prodProdProdComm α β α' β')).2 ?_
  refine hull_tensor_asymmetric
    (F.image fun f (i : α × β) => f i.1 i.2)
    (F'.image fun f (i : α' × β') => f i.1 i.2)
    (G.image fun g (p : (α × β) × (α' × β')) => g (p.1.1,p.2.1) (p.1.2,p.2.2))
    (fun i => T i.1 i.2) (fun i => T' i.1 i.2) m hm h1 h2
    ((Nat.cast_le.2 Finset.card_image_le).trans hF)
    ((Nat.cast_le.2 Finset.card_image_le).trans hF') ?_ ?_ ?_ a b
  · exact Finset.forall_mem_image.2 fun f hf i => bF f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf i => bF' f hf i.1 i.2
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩

/-- Symmetric exponent 10, replacing GLN's existential witness 70. -/
theorem near_kronecker_10 :
    ∃ C : ℕ, C = 10 ∧ ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
      [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
      {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)}
      {T : Matrix α β K} {T' : Matrix α' β' K},
      2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
      F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, BddMatrix m f) → (∀ f ∈ F', BddMatrix m f) →
      (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) →
      NearMatrix (m^C) F T → NearMatrix (m^C) F' T' →
      NearMatrix m G (T ⊗ₖ T') := by
  refine ⟨10, rfl, ?_⟩
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 hF hF' bF bF' hG hT hT'
  have hpow : m^4 ≤ m^10 := by
    rw [show (10:ℕ) = 4+6 by decide, pow_add]
    have hm6 : 1 ≤ m^6 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ m^4 by positivity) (sub_nonneg.mpr hm6)]
  apply near_kronecker_asymmetric hm h1 h2 hF hF' bF bF' hG _ hT'
  intro L hL hAnn
  exact hT L (fun i j => (hL i j).trans hpow) hAnn

#print axioms Nightfall.GLN.nearMatrix_iff_hull
#print axioms Nightfall.GLN.near_kronecker_asymmetric
#print axioms Nightfall.GLN.near_kronecker_10
end
end Nightfall.GLN
