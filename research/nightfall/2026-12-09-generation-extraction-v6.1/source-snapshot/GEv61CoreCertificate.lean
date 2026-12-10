import GEv61CoreRepresentationDegree
import GESlowLeakRepresentationRule
import GESlowLeakLiteralInformationCatalogue

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound Nightfall.Route1Polylog
open Nightfall.ProductSpace.Transfer Nightfall.ProductSpace.Mixture
noncomputable section

/-- A finite coordinate interface. Representation rules may change both
the coordinate set and alphabet. -/
structure CoreSpace where
  I : Type
  A : Type
  finiteI : Fintype I
  finiteA : Fintype A
  eqI : DecidableEq I
  eqA : DecidableEq A
  nonemptyA : Nonempty A

attribute [instance] CoreSpace.finiteI CoreSpace.finiteA CoreSpace.eqI CoreSpace.eqA CoreSpace.nonemptyA

/-- Exactly the four constructive upper rules of v6.1 §5.3.
No certificate constructor assumes observation cost or a general
catalogue-soundness oracle. The source of a representation is arbitrary
finite, and decoder correctness is required on positive support only. -/
inductive CoreCertificate : (M : CoreSpace) → ((M.I → M.A) → ℝ) → ℕ → ℝ → ℕ → Prop
  | resolved {M : CoreSpace} (p : (M.I → M.A) → ℝ) (d : ℕ) (τ : ℝ) :
      (∀ x, 0 ≤ p x) → (∑ x, p x=1) → 0 < τ → τ ≤ 1 →
      (∀ f : (M.I → M.A) → ℝ, (∀ x,0 ≤ f x ∧ f x ≤ 1) →
        HasProdDegreeLE f d → loss p f (mean p f) ≤ τ) →
      CoreCertificate M p d τ 0
  | wyner {M : CoreSpace} (p : (M.I → M.A) → ℝ) (d : ℕ) (τ : ℝ) :
      (∀ x, 0 ≤ p x) → (∑ x, p x=1) → 0 < τ → τ ≤ 1 →
      CoreCertificate M p d τ (wynerLeafCharge p d τ)
  | restrict {M : CoreSpace} (p : (M.I → M.A) → ℝ) (d : ℕ) (τ : ℝ)
      (i : M.I) (δ : M.A → ℝ) (q : M.A → ℕ) :
      (∀ x,0 ≤ p x) → (∑ x,p x=1) → 0 < τ → τ ≤ 1 →
      (∑ a,sliceMass (fun x : M.I → M.A => x i) p a * δ a) ≤ τ →
      (∀ a, sliceMass (fun x : M.I → M.A => x i) p a = 0 → q a = 0) →
      (∀ a, 0 < sliceMass (fun x : M.I → M.A => x i) p a →
        CoreCertificate M (conditionalMass (fun x : M.I → M.A => x i) p a) d (δ a) (q a)) →
      CoreCertificate M p d τ ((univ.sup q)+1)
  | represent {M N : CoreSpace} (p : (M.I → M.A) → ℝ) (ν : (N.I → N.A) → ℝ)
      (enc : (N.I → N.A) → M.I → M.A) (L : M.I → Finset N.I)
      (b r d n : ℕ) (τ : ℝ) :
      (∀ y,0 ≤ ν y) → (∑ y,ν y=1) → 0 < τ → τ ≤ 1 →
      (∀ x,p x = sliceMass enc ν x) →
      (∀ i,(L i).card ≤ b) →
      (∀ i,∀ y y' : N.I → N.A,(∀ j ∈ L i,y j=y' j) → enc y i=enc y' i) →
      (rec : N.I → RecoveryTree M.I M.A N.A) →
      (∀ j,recoveryFits r (rec j)) →
      (∀ y,0 < ν y → ∀ j,recoveryEval (enc y) (rec j)=y j) →
      CoreCertificate N ν (b*d) τ n →
      CoreCertificate M p d τ (r*n)

/-- Degree zero targets are globally constant; hence no reads are needed
even when a representation has locality zero. -/
theorem core_degree_zero_cost (M : CoreSpace) (p : (M.I → M.A) → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) : ObservationCostAt p 0 τ 0 := by
  classical
  intro f hb hd
  let x0 : M.I → M.A := fun _ => Classical.choice (inferInstance : Nonempty M.A)
  obtain ⟨c,hc,hrep⟩ := hd
  have hf (x : M.I → M.A) : f x = f x0 := by
    rw [hrep x,hrep x0]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S = ∅
    · simp [hS,indMono]
    · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      apply Finset.sum_congr rfl
      intro a _
      rw [hc S hpos a,zero_mul,zero_mul]
  refine ⟨.stop (f x0),trivial,?_⟩
  rw [treeLoss_eq_original_mse]
  simp [evalRead,hf,hτ]

theorem core_certificate_sound {M : CoreSpace} {p : (M.I → M.A) → ℝ}
    {d : ℕ} {τ : ℝ} {k : ℕ} (h : CoreCertificate M p d τ k) :
    ObservationCostAt p d τ k := by
  induction h with
  | @resolved M p d τ hp0 hp1 hτ hτ1 hvar =>
    exact resolved_rule_observation_cost p d τ hvar
  | @wyner M p d τ hp0 hp1 hτ hτ1 =>
    by_cases hd : 1 ≤ d
    · exact slow_leak_polynomial_wyner_leaf p hp0 hp1 d hd τ hτ hτ1
    · have hz : d=0 := by omega
      subst d
      exact observation_cost_weaken_73 p 0 τ (Nat.zero_le _) (core_degree_zero_cost M p τ hτ.le)
  | @restrict M p d τ i δ q hp0 hp1 hτ hτ1 hδ hz hchild ih =>
    refine restriction_rule_observation_cost p hp0 d (univ.sup q) i δ τ hδ ?_
    intro a ha
    exact observation_cost_weaken_73 _ d _ (n := q a) (m := univ.sup q)
      (Finset.le_sup (f := q) (mem_univ a)) (ih a ha)
  | @represent M N p ν enc L b r d n τ hν0 hν1 hτ hτ1 hpush hL henc rec hr hrec hchild ih =>
    let a0 : N.A := Classical.choice (inferInstance : Nonempty N.A)
    let law : N.I → N.A → ℝ := fun _ a => if a=a0 then 1 else 0
    have hlaw : ∀ j, ∑ a,law j a=1 := by
      intro j
      simp [law]
    refine representation_rule_observation_cost p ν enc hν0 hpush b r d n τ ?_ rec hr hrec ih
    intro f hf
    exact core_representation_pullback_degree law hlaw enc L b d hL henc f hf

theorem core_certificate_minimum (M : CoreSpace) (p : (M.I → M.A) → ℝ)
    (d : ℕ) (τ : ℝ) (hp0 : ∀ x,0 ≤ p x) (hp1 : ∑ x,p x=1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ k, IsLeast {q | CoreCertificate M p d τ q} k ∧
      ObservationCostAt p d τ k ∧ k ≤ wynerLeafCharge p d τ := by
  classical
  let E : ∃ q, CoreCertificate M p d τ q :=
    ⟨_,.wyner p d τ hp0 hp1 hτ hτ1⟩
  let k := Nat.find E
  have hk : CoreCertificate M p d τ k := Nat.find_spec E
  exact ⟨k,⟨hk,fun _ hq => Nat.find_min' E hq⟩,core_certificate_sound hk,
    Nat.find_min' E (.wyner p d τ hp0 hp1 hτ hτ1)⟩

end
end Nightfall.GEv6
