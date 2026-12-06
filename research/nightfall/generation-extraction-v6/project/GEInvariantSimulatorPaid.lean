import GEInvariantSimulatorIdentity

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.OneQuery
open Nightfall.GEv6.ParallelOptimum
noncomputable section
variable {n : ℕ}

/-- Paid coordinates only. The value of the identity sector is synthesized. -/
def paidInvariantReadSet (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin (n+1)))
    (p : Word n → ℝ) (k : ℕ) (y : Word n) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ actualSourceReadSet (identityCode C) S
    (identityLaw p) k (includeIdentity y)

theorem paid_invariant_read_count (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin (n+1)))
    (p : Word n → ℝ) (k : ℕ) (y : Word n) :
    (paidInvariantReadSet C S p k y).card ≤
      (actualSourceReadSet (identityCode C) S (identityLaw p) k (includeIdentity y)).card := by
  rw [← Finset.card_image_of_injective (paidInvariantReadSet C S p k y) (Fin.succ_injective n)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hj).2

theorem paid_invariant_estimate_congr (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin (n+1))) (pw : Fin (n+1) → ℝ) (Kh : Fin (n+1) → Fin (n+1) → ℂ)
    (p : Word n → ℝ) (k : ℕ) (y y' : Word n)
    (h : ∀ i ∈ paidInvariantReadSet C S p k y, y i = y' i) :
    actualSourceEstimate (identityCode C) S pw Kh (identityLaw p) k (includeIdentity y) =
      actualSourceEstimate (identityCode C) S pw Kh (identityLaw p) k (includeIdentity y') := by
  apply actual_source_estimate_congr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro _
    rw [include_identity_zero,include_identity_zero]
  · intro hj
    rw [include_identity_succ,include_identity_succ]
    exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

/-- Corollary 5.8 over N paid coordinates and a separate identity branch. -/
theorem invariant_source_simulator_paid (C : Submodule (ZMod 2) (Word n))
    (p : Word n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hi : ∀ x (c : C), p (x+c.val)=p x)
    (pw : Fin (n+1) → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a,pw a=1)
    (Kh : Fin (n+1) → Fin (n+1) → ℂ) (hK : IsEffect Kh) (η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset (Fin (n+1))) (k : ℕ),
      (∑ y, p y * (actualAccept pw Kh (includeIdentity y) -
        actualSourceEstimate (identityCode C) S pw Kh (identityLaw p) k (includeIdentity y))^2) ≤ 2*η ∧
      ∀ y : Word n, ((paidInvariantReadSet C S p k y).card : ℝ) ≤
        min (Module.finrank (ZMod 2) C : ℝ) (Real.log (n+1) / (2*η*Real.log 2)) +
        4 * (entropy (sliceMass (cosetSet C) p) / Real.log 2) / η + 2 := by
  have hp' : ∀ y, 0 ≤ identityLaw p y := slice_nonneg includeIdentity p hp
  have hp1' : ∑ y, identityLaw p y = 1 := by
    have h := Extraction.sum_sliceMass_mul (includeIdentity (n := n)) p (fun _ => (1 : ℝ))
    simpa only [identityLaw,mul_one,hp1] using h
  obtain ⟨S,k,hE,hB⟩ := invariant_source_simulator_tight (identityCode C)
    (identityLaw p) hp' hp1' (identity_law_invariant C p hi) pw hpw hpw1 Kh hK η hη
  refine ⟨S,k,?_,?_⟩
  · let f := fun y => (actualAccept pw Kh y -
      actualSourceEstimate (identityCode C) S pw Kh (identityLaw p) k y)^2
    have h := Extraction.sum_sliceMass_mul (includeIdentity (n := n)) p f
    exact h.ge.trans hE
  · intro y
    have hc : ((paidInvariantReadSet C S p k y).card : ℝ) ≤
        ((actualSourceReadSet (identityCode C) S (identityLaw p) k (includeIdentity y)).card : ℝ) := by
      exact_mod_cast paid_invariant_read_count C S p k y
    have hb := hB (includeIdentity y)
    simp only [identity_code_finrank,identity_coset_entropy,Nat.cast_add,Nat.cast_one] at hb
    exact hc.trans hb

end
end Nightfall.GEv6.Mix
