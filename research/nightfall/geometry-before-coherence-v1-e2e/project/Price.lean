import Incidence

namespace Nightfall.GeometryBeforeCoherence
open Finset
open scoped BigOperators

-- Coefficient model of a placed tensor, with one finite basis at each site.
abbrev Coeff (P A : Type) := (P → A) → ℂ

variable {P A B : Type} [Fintype P] [Fintype A] [Fintype B]

noncomputable def localApply (K : P → B → A → ℂ) (T : Coeff P A) : Coeff P B := by
  classical
  exact fun y => ∑ x : P → A, (∏ i : P, K i (y i) (x i))*T x

def siteProduct (T : Coeff P A) (U : Coeff P B) : Coeff P (A × B) :=
  fun y => T (fun i => (y i).1)*U (fun i => (y i).2)

/-- The two properties of the placed spectral price used in the manuscript,
together with its standard nonzero-scalar invariance. The latter follows
from mutual restriction at one site, and is recorded explicitly here.
No existence or wire-length theorem is asserted by this interface. -/
structure PlacedPrice (P : Type) [Fintype P] where
  H : (A : Type) → [Fintype A] → Coeff P A → ℝ
  mono : ∀ (A B : Type) [Fintype A] [Fintype B]
    (K : P → B → A → ℂ) (T : Coeff P A),
    H B (localApply K T) ≤ H A T
  add : ∀ (A B : Type) [Fintype A] [Fintype B]
    (T : Coeff P A) (U : Coeff P B),
    H (A × B) (siteProduct T U) = H A T + H B U
  scalar : ∀ (A : Type) [Fintype A] (T : Coeff P A) (c : ℂ),
    c ≠ 0 → H A (fun x => c*T x) = H A T

noncomputable def diagEmbed [DecidableEq A] (T : Coeff P A) : Coeff P (A × A) :=
  fun y => if ∀ i, (y i).1 = (y i).2 then T (fun i => (y i).1) else 0

noncomputable def diagK [DecidableEq A] : P → (A × A) → A → ℂ :=
  fun _ y x => if y.1=x ∧ y.2=x then 1 else 0

noncomputable def diagExtractK [DecidableEq A] : P → A → (A × A) → ℂ :=
  fun _ y x => if x.1=y ∧ x.2=y then 1 else 0

theorem prod_delta {Q : Type} [Fintype Q] (p : Q → Prop) [DecidablePred p] :
    (∏ i : Q, (if p i then (1:ℂ) else 0)) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    have hz : (∏ i : Q, (if p i then (1:ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hz,if_neg]
    exact fun hh => hj (hh j)

theorem diag_embedding [DecidableEq A] (T : Coeff P A) :
    localApply (diagK (P:=P) (A:=A)) T = diagEmbed T := by
  classical
  funext y
  unfold localApply diagEmbed diagK
  by_cases h : ∀ i, (y i).1 = (y i).2
  · rw [if_pos h]
    let a : P → A := fun i => (y i).1
    rw [Finset.sum_eq_single a]
    · have hp : ∀ i : P, (y i).1=a i ∧ (y i).2=a i :=
        fun i => ⟨rfl,(h i).symm⟩
      simp [hp,a]
    · intro b hb hba
      have hn : ¬ ∀ i : P, (y i).1=b i ∧ (y i).2=b i := by
        intro hh
        apply hba
        funext i
        exact (hh i).1.symm
      rw [prod_delta,if_neg hn,zero_mul]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : ¬ ∀ i : P, (y i).1=b i ∧ (y i).2=b i :=
      fun hh => h (fun i => (hh i).1.trans (hh i).2.symm)
    rw [prod_delta,if_neg hn,zero_mul]

theorem diag_extraction [DecidableEq A] (T : Coeff P A) :
    localApply (diagExtractK (P:=P) (A:=A)) (diagEmbed T) = T := by
  classical
  funext y
  unfold localApply diagExtractK
  let a : P → A × A := fun i => (y i,y i)
  rw [Finset.sum_eq_single a]
  · simp [a,diagEmbed]
  · intro b hb hba
    have hn : ¬ ∀ i : P, (b i).1=y i ∧ (b i).2=y i := by
      intro hh
      apply hba
      funext i
      exact Prod.ext (hh i).1 (hh i).2
    rw [prod_delta,if_neg hn,zero_mul]
  · simp

theorem diag_price [DecidableEq A] (H : PlacedPrice P) (T : Coeff P A) :
    H.H (A × A) (diagEmbed T) = H.H A T := by
  apply le_antisymm
  · rw [← diag_embedding]
    exact H.mono A (A × A) diagK T
  · have h := H.mono (A × A) A diagExtractK (diagEmbed T)
    rw [diag_extraction] at h
    exact h

-- For any nonempty finite code, the indicator tensor has real coefficients.
noncomputable def codeTensor (C : Finset (P → A)) : Coeff P A := by
  classical
  exact fun x => if x ∈ C then 1 else 0

noncomputable def coherentTensor (C : Finset (P → A)) : Coeff P (A × A) :=
  fun y => ((C.card : ℂ)⁻¹) * siteProduct (codeTensor C) (codeTensor C) y

noncomputable def dephasedTensor [DecidableEq A] (C : Finset (P → A)) :
    Coeff P (A × A) :=
  fun y => ((C.card : ℂ)⁻¹) * diagEmbed (codeTensor C) y

-- Actual matrix coefficients of |Psi><Psi| and complete computational dephasing.
-- Real 0/1 code coefficients avoid any conjugation-invariance assumption on H.
theorem universal_same_placement_gap [DecidableEq A] (H : PlacedPrice P)
    (C : Finset (P → A)) (hC : C.Nonempty) :
    H.H (A × A) (coherentTensor C) = 2*H.H (A × A) (dephasedTensor C) := by
  have hc : (C.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hC)
  have hinv := inv_ne_zero hc
  unfold coherentTensor dephasedTensor
  rw [H.scalar _ _ _ hinv, H.scalar _ _ _ hinv, H.add, diag_price]
  ring

noncomputable def actualCode (n : ℕ) : Finset (Site n → ZMod 2) := by
  classical
  exact Finset.univ.image (eval n)

theorem actualCode_nonempty (n : ℕ) : (actualCode n).Nonempty := by
  classical
  refine ⟨eval n (zero n),?_⟩
  simp [actualCode]

theorem tensor_code_price_gap (n : ℕ) (H : PlacedPrice (Site n)) :
    H.H (ZMod 2 × ZMod 2) (coherentTensor (actualCode n)) =
      2*H.H (ZMod 2 × ZMod 2) (dephasedTensor (actualCode n)) :=
  universal_same_placement_gap H _ (actualCode_nonempty n)

end Nightfall.GeometryBeforeCoherence
