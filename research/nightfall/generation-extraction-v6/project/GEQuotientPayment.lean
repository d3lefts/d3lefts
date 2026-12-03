import GEEntropyPayment
import GEOptimize
import GEOneQueryFourier

/-! Actual entropy drop on a two-point quotient and under further
coarsening. This is the missing analytic step of the original-label
scheduler, not an assumed entropy debit per round. -/
namespace Nightfall.GEv6
open Finset Real

section Coarsening
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

theorem entropy_law_nonnegative (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) : 0 ≤ entropy p := by
  unfold entropy
  apply Finset.sum_nonneg
  intro x _
  apply Real.negMulLog_nonneg (hp x)
  have h : p x ≤ ∑ y, p y :=
    Finset.single_le_sum (fun y _ => hp y) (mem_univ x)
  rwa [ht] at h

theorem deterministic_entropy_drop (c : X → Y) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) : entropy (sliceMass c p) ≤ entropy p := by
  rw [entropy_coarsening c p hp]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro y _
  by_cases h : sliceMass c p y = 0
  · simp [h]
  · exact mul_nonneg (slice_nonneg c p hp y)
      (entropy_law_nonnegative _ (conditional_nonneg c p hp y)
        (conditional_total c p y h))

theorem slice_compose (c : X → Y) (d : Y → Z) (p : X → ℝ) :
    sliceMass d (sliceMass c p) = sliceMass (d ∘ c) p := by
  classical
  funext z
  unfold sliceMass
  have he (y : Y) : (if d y = z then ∑ x, if c x = y then p x else 0 else 0) =
      ∑ x, if d y = z then (if c x = y then p x else 0) else 0 := by
    by_cases h : d y = z <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (c x)]
  · simp
  · intro y _ hy
    by_cases h : d y = z <;> simp [h,Ne.symm hy]
  · simp

end Coarsening

section Pair
variable {G K : Type*} [Fintype G] [DecidableEq G]
  [Fintype K] [DecidableEq K]

/-- A two-point quotient with exact fibers. No probability assumption
is required for the formula for the pushed-forward mass. -/
theorem pair_fiber_mass (c : G → K) (T : G ≃ G)
    (hfix : ∀ x, T x ≠ x)
    (hf : ∀ x y, c y = c x ↔ y = x ∨ y = T x)
    (p : G → ℝ) (x : G) :
    sliceMass c p (c x) = p x + p (T x) := by
  classical
  have hs : (univ.filter fun y => c y = c x) = {x,T x} := by
    ext y
    simp [hf]
  unfold sliceMass
  rw [← Finset.sum_filter,hs,Finset.sum_pair (Ne.symm (hfix x))]

theorem paired_label_sum (c : G → K) (T : G ≃ G)
    (hfix : ∀ x, T x ≠ x)
    (hf : ∀ x y, c y = c x ↔ y = x ∨ y = T x)
    (p : G → ℝ) :
    (∑ x, Real.negMulLog (sliceMass c p (c x))) =
      2 * entropy (sliceMass c p) := by
  classical
  have h (k : K) :
      (∑ x : G, if c x = k then negMulLog (sliceMass c p k) else 0) =
        2 * negMulLog (sliceMass c p k) := by
    by_cases hex : ∃ x : G, c x = k
    · obtain ⟨x,rfl⟩ := hex
      have hs : (univ.filter fun y : G => c y = c x) = {x,T x} := by
        ext y
        simp [hf]
      rw [← Finset.sum_filter,hs,Finset.sum_pair (Ne.symm (hfix x))]
      ring
    · push_neg at hex
      have hm : sliceMass c p k = 0 := by simp [sliceMass,hex]
      simp [hm,hex]
  calc
    _ = ∑ x : G, ∑ k : K,
          if c x = k then negMulLog (sliceMass c p k) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (c x)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [h]
      rw [← Finset.mul_sum]
      rfl

/-- Summing the certified sharp two-atom inequality over a fixed-point-free
pair quotient charges each pair twice, exactly as harmonic overlap does. -/
theorem actual_pair_quotient_entropy_payment (c : G → K) (T : G ≃ G)
    (hfix : ∀ x, T x ≠ x)
    (hf : ∀ x y, c y = c x ↔ y = x ∨ y = T x)
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    Real.log 2 * (∑ x, harmonic (p x) (p (T x))) ≤
      entropy p - entropy (sliceMass c p) := by
  classical
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset G)) =>
    pair_entropy_payment (p x) (p (T x)) (hp x) (hp (T x)))
  simp_rw [← pair_fiber_mass c T hfix hf p] at h
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp T (fun x => negMulLog (p x)),
    paired_label_sum c T hfix hf p] at h
  change 2*Real.log 2*(∑ x, harmonic (p x) (p (T x))) ≤
    entropy p + entropy p - 2*entropy (sliceMass c p) at h
  linarith

end Pair

section BinaryQuotient
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
  [Fintype G] [DecidableEq G]

theorem binary_add_self_zero (x : G) : x+x=0 := by
  rw [← two_smul (ZMod 2) x,show (2:ZMod 2)=0 by decide,zero_smul]

theorem binary_span_one (v x : G) :
    x ∈ Submodule.span (ZMod 2) ({v} : Set G) ↔ x=0 ∨ x=v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    have hall : ∀ b : ZMod 2, b=0 ∨ b=1 := by decide
    have h : a=0 ∨ a=1 := hall a
    rcases h with rfl|rfl
    · exact Or.inl (by simpa using ha.symm)
    · exact Or.inr (by simpa using ha.symm)
  · rintro (rfl|rfl)
    · exact ⟨0,zero_smul _ _⟩
    · exact ⟨1,one_smul _ _⟩

/-- The true vector-space quotient by span(v), not an arbitrary map
assumed to merge pairs. -/
theorem binary_quotient_fiber (v x y : G) :
    (Submodule.Quotient.mk y : G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) =
      Submodule.Quotient.mk x ↔ y=x ∨ y=x+v := by
  rw [Submodule.Quotient.eq,binary_span_one]
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by simpa [add_comm] using sub_eq_iff_eq_add.mp h)
  · rintro (rfl|rfl)
    · simp
    · right; abel

noncomputable def pairQuotientMass (v : G) (p : G → ℝ) :
    (G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) → ℝ := by
  classical
  letI : Fintype (G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) := Fintype.ofFinite _
  exact sliceMass (Submodule.Quotient.mk) p

/-- Actual quotient entropy debit in nats; division by log 2 gives
precisely the harmonic-overlap debit in bits used in Section 4.2. -/
theorem binary_quotient_entropy_payment (v : G) (hv : v ≠ 0)
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) :
    letI : Fintype (G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) := Fintype.ofFinite _
    Real.log 2 * overlap p translateEquiv v ≤
      entropy p - entropy (pairQuotientMass v p) := by
  classical
  letI : Fintype (G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) := Fintype.ofFinite _
  let T : G ≃ G := { toFun := fun x => x+v, invFun := fun x => x-v,
    left_inv := fun x => (by simp), right_inv := fun x => (by simp) }
  have hfix (x : G) : T x ≠ x := by
    intro h
    change x+v=x at h
    exact hv (add_left_cancel (h.trans (add_zero x).symm))
  have hf (x y : G) :
      (Submodule.Quotient.mk y : G ⧸ Submodule.span (ZMod 2) ({v} : Set G)) =
        Submodule.Quotient.mk x ↔ y=x ∨ y=T x :=
    binary_quotient_fiber v x y
  have h := actual_pair_quotient_entropy_payment
    (fun x => (Submodule.Quotient.mk x : G ⧸ Submodule.span (ZMod 2) ({v} : Set G)))
    T hfix hf p hp
  change Real.log 2 * overlap p translateEquiv v ≤
    entropy p - entropy (pairQuotientMass v p) at h
  exact h

end BinaryQuotient
end Nightfall.GEv6
