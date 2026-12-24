import Nightfall.Composition
import Nightfall.ArcOrder

/-!
# The Calculus of Structure: order lemma, min-plus law, scoped representation

Consolidated core C5 (draft of 23 Dec 2026: Theorem 12.8, Corollary 13.5, the order
half of Theorem 20.1), the union half of C1 (Proposition 13.1), and Theorem 3.2(1).

An arc is a ring homomorphism `ψ : R → K⟦ε⟧`; `idealOrder ψ J` is the least order of
`ψ f` over `f ∈ J` (`⊤` for the zero ideal).
-/

open MvPolynomial
open Nightfall.Recoverability

namespace Nightfall.Calculus

variable {K : Type*} [Field K]

section OrderLemma
variable {R : Type*} [CommRing R] (ψ : R →+* PowerSeries K)

/-- Elements of order at least `n` along the arc form an ideal. -/
noncomputable def orderIdeal (n : ℕ∞) : Ideal R where
  carrier := {x | n ≤ (ψ x).order}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact le_trans (le_min ha hb) (PowerSeries.min_order_le_order_add _ _)
  zero_mem' := by simp [PowerSeries.order_zero]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, PowerSeries.order_mul] at *
    exact le_trans hx le_add_self

theorem le_idealOrder_iff {J : Ideal R} {n : ℕ∞} :
    n ≤ idealOrder ψ J ↔ J ≤ orderIdeal ψ n := by
  constructor
  · intro h x hx
    exact le_trans h (idealOrder_le ψ hx)
  · intro h
    exact le_idealOrder ψ fun f hf => h hf

/-- Order of a finite sum of ideals is the minimum. -/
theorem idealOrder_biSup {ι : Type*} (s : Finset ι) (J : ι → Ideal R) :
    idealOrder ψ (⨆ i ∈ s, J i) = ⨅ i ∈ s, idealOrder ψ (J i) := by
  apply le_antisymm
  · apply le_iInf₂
    intro i hi
    exact idealOrder_anti ψ (le_biSup J hi)
  · rw [le_idealOrder_iff]
    apply iSup₂_le
    intro i hi
    rw [← le_idealOrder_iff]
    exact iInf₂_le i hi

/-- Order is additive on products of ideals. -/
theorem idealOrder_mul (J J' : Ideal R) :
    idealOrder ψ (J * J') = idealOrder ψ J + idealOrder ψ J' := by
  apply le_antisymm
  · obtain ⟨f, hf, ef⟩ := idealOrder_attained ψ J
    obtain ⟨g, hg, eg⟩ := idealOrder_attained ψ J'
    calc idealOrder ψ (J * J') ≤ (ψ (f * g)).order := idealOrder_le ψ (Ideal.mul_mem_mul hf hg)
      _ = idealOrder ψ J + idealOrder ψ J' := by rw [map_mul, PowerSeries.order_mul, ef, eg]
  · rw [le_idealOrder_iff, Ideal.mul_le]
    intro f hf g hg
    show _ ≤ (ψ (f * g)).order
    rw [map_mul, PowerSeries.order_mul]
    exact add_le_add (idealOrder_le ψ hf) (idealOrder_le ψ hg)

/-- Extending an ideal along a ring map: order along `ψ` equals order along `ψ ∘ φ`. -/
theorem idealOrder_map {S : Type*} [CommRing S] (φ : S →+* R) (J : Ideal S) :
    idealOrder ψ (J.map φ) = idealOrder (ψ.comp φ) J := by
  apply le_antisymm
  · apply le_idealOrder
    intro f hf
    exact idealOrder_le ψ (Ideal.mem_map_of_mem φ hf)
  · rw [le_idealOrder_iff, Ideal.map_le_iff_le_comap]
    intro f hf
    show _ ≤ (ψ (φ f)).order
    exact idealOrder_le (ψ.comp φ) hf

theorem idealOrder_top : idealOrder ψ (⊤ : Ideal R) = 0 := by
  apply le_antisymm
  · have := idealOrder_le ψ (Submodule.mem_top (x := (1 : R)))
    rwa [map_one, PowerSeries.order_one] at this
  · exact bot_le

/-- Order of a finite product of ideals is the sum of the orders. -/
theorem idealOrder_prod {ι : Type*} (s : Finset ι) (J : ι → Ideal R) :
    idealOrder ψ (∏ i ∈ s, J i) = ∑ i ∈ s, idealOrder ψ (J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, idealOrder_top]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, idealOrder_mul, ih]

/-- **Orders over transversals (Corollary 13.5, abstract form).** For any finite family
`𝒯` of finite sets of rows, the order of `Σ_{T ∈ 𝒯} ∏_{v ∈ T} J_v` is
`min_{T ∈ 𝒯} Σ_{v ∈ T} ord J_v`. -/
theorem idealOrder_sum_prod {ι κ : Type*} (𝒯 : Finset κ) (T : κ → Finset ι)
    (J : ι → Ideal R) :
    idealOrder ψ (⨆ t ∈ 𝒯, ∏ v ∈ T t, J v) = ⨅ t ∈ 𝒯, ∑ v ∈ T t, idealOrder ψ (J v) := by
  rw [idealOrder_biSup]
  simp_rw [idealOrder_prod]

end OrderLemma

open Nightfall.Composition

section MinPlus
variable [DecidableEq K] {ι κ σ' τ' : Type*} [Fintype ι] [Fintype κ]

/-- **Min-plus law (Theorem 12.8).** For block codes over any field, any sets, and any
arc `ψ` of the composite parameter ring, the order of `J_r(A × B)` is
`min_{i+j=r} (e^A_i + e^B_j)`, where `e^A`, `e^B` are the orders along the
restricted arcs `ψ ∘ inl`, `ψ ∘ inr`. -/
theorem minplus_law (ψ : MvPolynomial (σ' ⊕ τ') K →+* PowerSeries K)
    (φ : ι → MvPolynomial σ' K) (φ' : κ → MvPolynomial τ' K)
    (A : Set (σ' → K)) (B : Set (τ' → K)) (r : ℕ) :
    idealOrder ψ (obstruction (blockCode φ φ') (prodSet A B) r) =
      ⨅ i ∈ Finset.range (r + 1),
        (idealOrder (ψ.comp (rename (R := K) (Sum.inl : σ' → σ' ⊕ τ')).toRingHom)
            (obstruction φ A i) +
          idealOrder (ψ.comp (rename (R := K) (Sum.inr : τ' → σ' ⊕ τ')).toRingHom)
            (obstruction φ' B (r - i))) := by
  rw [obstruction_block, idealOrder_biSup]
  refine iInf_congr fun i => iInf_congr fun _ => ?_
  rw [idealOrder_mul]
  exact congrArg₂ (· + ·) (idealOrder_map ψ _ _) (idealOrder_map ψ _ _)

end MinPlus

section Edits
variable [DecidableEq K] {ι : Type*} [Fintype ι]

/-- **Edits commute with unions (Proposition 13.1, first identity).** -/
theorem editNbhd_iUnion {L : Type*} (S : L → Set (ι → K)) (s : ℕ) :
    editNbhd (⋃ j, S j) s = ⋃ j, editNbhd (S j) s := by
  ext x
  simp only [editNbhd, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨j, hy⟩, h⟩; exact ⟨j, y, hy, h⟩
  · rintro ⟨j, y, hy, h⟩; exact ⟨y, ⟨j, hy⟩, h⟩

theorem editChain_mono_set {Y Y' : Set (ι → K)} (h : Y ⊆ Y') (r : ℕ) :
    editChain Y r ⊆ editChain Y' r := by
  cases r with
  | zero => exact fun x hx => hx
  | succ s =>
    rintro x ⟨y, hy, hd⟩
    exact ⟨y, h hy, hd⟩

/-- Zariski closure as the zero set of the vanishing ideal. -/
def zariskiClosure {σ : Type*} (A : Set (σ → K)) : Set (σ → K) :=
  {a | ∀ f ∈ vanishingIdeal A, MvPolynomial.eval a f = 0}

theorem subset_zariskiClosure {σ : Type*} (A : Set (σ → K)) : A ⊆ zariskiClosure A := by
  intro a ha f hf
  exact (mem_vanishingIdeal A f).mp hf a ha

theorem eval_aeval_shift {σ : Type*} (φ : ι → MvPolynomial σ K) (c : ι → K)
    (F : MvPolynomial ι K) (a : σ → K) :
    MvPolynomial.eval a (MvPolynomial.aeval (fun i => φ i + C (c i)) F) =
      MvPolynomial.eval (fun i => encode φ a i + c i) F := by
  rw [eval_aeval_mv]
  have e : (fun i => MvPolynomial.eval a (φ i + C (c i))) = fun i => encode φ a i + c i := by
    funext i; simp [encode]
  rw [e]

/-- **Scoped representation (Theorem 3.2(1)).** The failure ideals of an edit system
depend only on `I(A)`: `I(Z_r(A)) = I(Z_r(Ā))`, `Ā` the Zariski closure. -/
theorem vanishingIdeal_editChain_closure {σ : Type*} (φ : ι → MvPolynomial σ K)
    (A : Set (σ → K)) (r : ℕ) :
    vanishingIdeal (editChain (encode φ '' A) r) =
      vanishingIdeal (editChain (encode φ '' zariskiClosure A) r) := by
  classical
  apply le_antisymm
  · intro F hF
    rw [mem_vanishingIdeal] at hF ⊢
    intro x hx
    cases r with
    | zero => exact absurd hx (Set.notMem_empty x)
    | succ s =>
      obtain ⟨_, ⟨a', ha', rfl⟩, hd⟩ := hx
      set c : ι → K := fun i => x i - encode φ a' i
      set G := MvPolynomial.aeval (fun i => φ i + C (c i)) F
      have hG : G ∈ vanishingIdeal A := by
        rw [mem_vanishingIdeal]
        intro a ha
        rw [eval_aeval_shift]
        apply hF
        refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
        have : hamming (fun i => encode φ a i + c i) (encode φ a) =
            hamming x (encode φ a') := by
          unfold hamming
          apply Finset.sum_congr rfl
          intro i _
          simp only [c]
          by_cases h : x i = encode φ a' i
          · simp [h]
          · have h' : x i - encode φ a' i ≠ 0 := sub_ne_zero.mpr h
            simp [h, h']
        rw [this]; exact hd
      have := ha' G hG
      rw [eval_aeval_shift] at this
      have hx' : (fun i => encode φ a' i + c i) = x := by
        funext i; simp [c]
      rwa [hx'] at this
  · apply vanishingIdeal_antitone
    exact editChain_mono_set (Set.image_mono (subset_zariskiClosure A)) r

end Edits

end Nightfall.Calculus
