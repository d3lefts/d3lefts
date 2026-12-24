import RCDefs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Polarization and symmetric powers

`Sym^r(L)` is spanned by the powers `x^{⊗r}`, `x ∈ L`, whenever `r!` is invertible. -/

open scoped TensorProduct
open Finset

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Polar

variable {K : Type} [Field K] {V N : Type} [AddCommGroup V] [Module K V] [AddCommGroup N]
  [Module K N]

theorem alt_sum_supersets (r : ℕ) (T : Finset (Fin r)) :
    ∑ s : Finset (Fin r), (if T ⊆ s then (-1 : ℤ) ^ sᶜ.card else 0) =
      if T = univ then 1 else 0 := by
  have h1 : ∑ s : Finset (Fin r), (if T ⊆ s then (-1 : ℤ) ^ sᶜ.card else 0) =
      ∑ s : Finset (Fin r), (if s ⊆ Tᶜ then (-1 : ℤ) ^ s.card else 0) := by
    refine Fintype.sum_equiv (Equiv.mk (fun s => sᶜ) (fun s => sᶜ) compl_compl compl_compl)
      _ _ fun s => ?_
    have : T ⊆ s ↔ sᶜ ⊆ Tᶜ := (Finset.compl_subset_compl).symm
    by_cases h : T ⊆ s
    · rw [if_pos h]
      exact (if_pos (this.mp h)).symm
    · rw [if_neg h]
      exact (if_neg fun h' => h (this.mpr h')).symm
  rw [h1, ← Finset.sum_filter]
  have h2 : (univ.filter fun s : Finset (Fin r) => s ⊆ Tᶜ) = Tᶜ.powerset := by
    ext s
    simp
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  by_cases h : T = univ
  · simp [h]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (by simpa using h')

/-- **Polarization.** The sum of a multilinear map over all orderings of `x` is an alternating
sum of its values on the diagonal. -/
theorem polarization (r : ℕ) (f : MultilinearMap K (fun _ : Fin r => V) N) (x : Fin r → V) :
    ∑ e : Equiv.Perm (Fin r), f (fun i => x (e i)) =
      ∑ s : Finset (Fin r), ((-1 : ℤ) ^ sᶜ.card) • f (fun _ => ∑ i ∈ s, x i) := by
  classical
  have hexp : ∀ s : Finset (Fin r), f (fun _ => ∑ i ∈ s, x i) =
      ∑ g : Fin r → Fin r, if univ.image g ⊆ s then f (fun i => x (g i)) else 0 := by
    intro s
    rw [f.map_sum_finset (fun _ j => x j) (fun _ => s), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g
    simp [Fintype.mem_piFinset, Finset.image_subset_iff]
  have hR : ∑ s : Finset (Fin r), ((-1 : ℤ) ^ sᶜ.card) • f (fun _ => ∑ i ∈ s, x i) =
      ∑ g : Fin r → Fin r, (if univ.image g = univ then (1 : ℤ) else 0) •
        f (fun i => x (g i)) := by
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← alt_sum_supersets, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : univ.image g ⊆ s
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, smul_zero, zero_smul]
  rw [hR]
  refine Finset.sum_of_injOn (fun e : Equiv.Perm (Fin r) => (e : Fin r → Fin r))
    (fun a _ b _ h => DFunLike.coe_injective h) (fun _ _ => mem_coe.mpr (mem_univ _)) ?_ ?_
  · intro g _ hg
    rw [if_neg, zero_smul]
    intro h
    apply hg
    have hs : Function.Surjective g := by
      intro y
      have : y ∈ univ.image g := by rw [h]; exact mem_univ y
      obtain ⟨z, _, hz⟩ := mem_image.mp this
      exact ⟨z, hz⟩
    exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, by simp, rfl⟩
  · intro e _
    rw [if_pos, one_smul]
    exact Finset.image_univ_of_surjective e.surjective

end Polar

section Sym

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem tpow_mem_symPow (r : ℕ) (L : Submodule K V) {x : V} (hx : x ∈ L) :
    tpow K r x ∈ symPow r L := by
  refine ⟨⟨PiTensorProduct.tprod K fun _ => (⟨x, hx⟩ : L), ?_⟩, fun e => ?_⟩
  · exact (PiTensorProduct.map_tprod (fun _ : Fin r => L.subtype) fun _ => (⟨x, hx⟩ : L)).trans rfl
  · unfold tpow
    exact PiTensorProduct.reindex_tprod e (fun _ => x)

theorem moments_le_symPow (r : ℕ) (L : Submodule K V) :
    moments r (L : Set V) ≤ symPow r L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact tpow_mem_symPow r L hx

/-- The sum of all permutations of the factors. -/
noncomputable def symSum (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (r : ℕ) :
    (⨂[K] _ : Fin r, V) →ₗ[K] ⨂[K] _ : Fin r, V :=
  ∑ e : Equiv.Perm (Fin r), (PiTensorProduct.reindex K (fun _ => V) e).toLinearMap

theorem symSum_tprod (r : ℕ) (y : Fin r → V) :
    symSum K V r (PiTensorProduct.tprod K y) =
      ∑ s : Finset (Fin r), ((-1 : ℤ) ^ sᶜ.card) • tpow K r (∑ i ∈ s, y i) := by
  have h := polarization r (PiTensorProduct.tprod K (s := fun _ : Fin r => V)) y
  unfold tpow
  rw [← h, symSum, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun e => ?_
  exact PiTensorProduct.reindex_tprod e y

/-- **Symmetric tensors are spanned by powers** when `r!` is invertible. -/
theorem symPow_eq_moments {r : ℕ} (hr : (r.factorial : K) ≠ 0) (L : Submodule K V) :
    symPow r L = moments r (L : Set V) := by
  refine le_antisymm ?_ (moments_le_symPow r L)
  rintro t ⟨⟨s, rfl⟩, hsym⟩
  set t := PiTensorProduct.map (R := K) (fun _ : Fin r => L.subtype) s with ht
  have hsum : symSum K V r t = (r.factorial : K) • t := by
    rw [symSum, LinearMap.sum_apply]
    have : ∀ e ∈ (univ : Finset (Equiv.Perm (Fin r))),
        (PiTensorProduct.reindex K (fun _ => V) e).toLinearMap t = t := fun e _ => hsym e
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have key : ∀ s : ⨂[K] _ : Fin r, L,
      symSum K V r (PiTensorProduct.map (R := K) (fun _ : Fin r => L.subtype) s) ∈
        moments r (L : Set V) := by
    intro s
    induction s using PiTensorProduct.induction_on with
    | smul_tprod c y =>
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, symSum_tprod]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ => ?_)
      have hp : tpow K r (∑ i ∈ S, L.subtype (y i)) ∈ moments r (L : Set V) :=
        Submodule.subset_span ⟨∑ i ∈ S, L.subtype (y i),
          Submodule.sum_mem _ fun i _ => (y i).2, rfl⟩
      exact zsmul_mem hp _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
  have h := key s
  rw [← ht, hsum] at h
  have h' := Submodule.smul_mem _ ((r.factorial : K)⁻¹) h
  rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at h'

theorem moments_iUnion {T : Type} (r : ℕ) (L : T → Set V) :
    moments (K := K) r (⋃ t, L t) = ⨆ t, moments r (L t) := by
  unfold moments
  rw [Set.image_iUnion, Submodule.span_iUnion]

/-- **Moment duality.** `O_r` is the space of common `r`-th moments of signed laws on `D` and on
`Z'_r`. -/
theorem defect_eq_moments {ι : Type} (v : ι → V) (D : Submodule K V) {r : ℕ}
    (hr : (r.factorial : K) ≠ 0) :
    defect v D r = moments r (D : Set V) ⊓ moments r (localSet K v r) := by
  unfold defect localSet
  rw [moments_iUnion, symPow_eq_moments hr]
  congr 1
  exact iSup_congr fun S => symPow_eq_moments hr _

/-- Members of `moments r Y` are finite signed combinations. -/
theorem mem_moments_iff (r : ℕ) (Y : Set V) (t : ⨂[K] _ : Fin r, V) :
    t ∈ moments r Y ↔ ∃ (n : ℕ) (a : Fin n → K) (x : Fin n → V), (∀ j, x j ∈ Y) ∧
      t = ∑ j, a j • tpow K r (x j) := by
  constructor
  · intro ht
    obtain ⟨n, a, g, hg⟩ := (Submodule.mem_span_set').mp ht
    choose x hx hxg using fun j => (g j).2
    exact ⟨n, a, x, hx, by rw [← hg]; exact Finset.sum_congr rfl fun j _ => by rw [hxg j]⟩
  · rintro ⟨n, a, x, hx, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x j, hx j, rfl⟩)

end Sym

end Nightfall.RealCond
