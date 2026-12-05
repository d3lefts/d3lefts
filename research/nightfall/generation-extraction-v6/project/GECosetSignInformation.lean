import GEMixCoset
import GEInfoTree

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {W : Type} [Fintype W]
attribute [local instance] quotFintype
noncomputable section

def fullRow (ℓ : ι → V) (σ : ι → ℝ) : (ι → Bool) → ℝ :=
  sliceMass (Xfull ℓ σ) (fun _ => 1 / (Fintype.card (AddChar V ℂ) : ℝ))

theorem fullRow_total (ℓ : ι → V) (σ : ι → ℝ) : ∑ x, fullRow ℓ σ x = 1 := by
  unfold fullRow sliceMass
  rw [sum_comm]
  have h : (Fintype.card (AddChar V ℂ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul,h]

/-- For the actual conditional rows of the one-query sign oracle,
I(X;ε(W)) is exactly the entropy charged by the sign decoder and is
bounded by I(X;W). Zero-probability pieces and sign fibers are allowed. -/
theorem coset_sign_information (ℓ : ι → V) (S : Finset ι) (p : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (σ : W → ι → ℝ) (hσ : ∀ w a, σ w a * σ w a = 1) :
    let z := fun w => Zdec ℓ S (σ w)
    let Q := fun w => fullRow ℓ (σ w)
    generatorInfo (sliceMass z p) (coarsenedRows z p Q) = entropy (sliceMass z p) ∧
      entropy (sliceMass z p) ≤ generatorInfo p Q := by
  let z := fun w => Zdec ℓ S (σ w)
  let Q := fun w => fullRow ℓ (σ w)
  let g (x : ι → Bool) := if h : ∃ w, x ∈ cosetOf ℓ (σ w) then z h.choose else fun _ => false
  have hQ (w : W) (x : ι → Bool) : 0 ≤ Q w x := slice_nonneg _ _ (fun _ => by positivity) _
  have hs (w : W) (x : ι → Bool) (hx : p w * Q w x ≠ 0) : g x = z w := by
    have hm : x ∈ cosetOf ℓ (σ w) := by
      by_contra hn
      have ht (s : AddChar V ℂ) : Xfull ℓ (σ w) s ≠ x := by
        intro he
        exact hn (he ▸ Xfull_mem_coset ℓ (σ w) s)
      have hzero : Q w x = 0 := by simp [Q,fullRow,sliceMass,ht]
      exact hx (by rw [hzero,mul_zero])
    have hw : ∃ t, x ∈ cosetOf ℓ (σ t) := ⟨w,hm⟩
    dsimp only [g]
    rw [dif_pos hw]
    exact Zdec_of_coset ℓ S _ _ (hσ _) (hσ w)
      (coset_eq_of_mem ℓ _ _ (hσ _) (hσ w) x hw.choose_spec hm)
  have h1 := fixed_generator_component_split g z p Q hp hQ (fun w => fullRow_total ℓ (σ w)) hs
  have h2 := finite_latent_info_chain z p Q hp
  have hpos : 0 ≤ ∑ k, sliceMass z p k * generatorInfo (conditionalMass z p k) Q := by
    apply sum_nonneg
    intro k _
    by_cases hk : sliceMass z p k = 0
    · simp [hk]
    · apply mul_nonneg (slice_nonneg z p hp k)
      apply generatorInfo_nonnegative _ _ _ (conditional_total z p k hk) hQ
      intro w
      unfold conditionalMass
      exact div_nonneg (by split <;> simp_all) (slice_nonneg z p hp k)
  change generatorInfo (sliceMass z p) (coarsenedRows z p Q) = entropy (sliceMass z p) ∧ _
  constructor <;> linarith

theorem decoded_budget_eq_information (ℓ : ι → V) (S : Finset ι) (p : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) (σ : W → ι → ℝ)
    (hσ : ∀ w a, σ w a * σ w a = 1) :
    let z := fun w => Zdec ℓ S (σ w)
    Hm (fun t => ∑ x, nuX ℓ S p σ x t) =
      generatorInfo (sliceMass z p) (coarsenedRows z p (fun w => fullRow ℓ (σ w))) := by
  dsimp only
  rw [budget_eq_entropy ℓ S p hp1 σ, (coset_sign_information ℓ S p hp σ hσ).1]
  congr 1
  funext t
  unfold sliceMass
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp

end
end Nightfall.GEv6.Mix
