import Models

namespace Nightfall.TensorCharacterV12.Wave6
open Finset
set_option maxHeartbeats 10000000
theorem primitive_small {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (h₂ : ∀ x : G, x+x=0) (hn : ∀ i, f i ≠ 0)
    (hi : Function.Injective f) (S : Finset I) (hs : S.card ≤ 2) :
    Primitive f S := by sorry

theorem project_degree {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p : Coeff I) (h : ℕ) (hp : Degree p h) :
    Degree (project f p) h := by sorry

theorem project_primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p : Coeff I) : PrimitiveCoeffs f (project f p) := by sorry

theorem deletion_degree {I : Type*} [Fintype I] [DecidableEq I]
    (U C : Finset I) (hCU : C ⊆ U) (hc : 3 ≤ C.card)
    (p : Coeff I) (h : ℕ) (hp : Degree p (h+3)) :
    Degree (deletion U C p) h := by sorry

theorem deletion_code {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (chi : G → ℝ)
    (U C : Finset I) (hCU : C ⊆ U) (hz : ∑ i ∈ C, f i = 0)
    (p : Coeff I) :
    codeEval f chi (deletion U C p) =
      ∑ V : Finset I, if U ⊆ V then p V*chi (∑ i ∈ V,f i) else 0 := by sorry

theorem remainder_degree {I T : Type*} [Fintype I] [DecidableEq I]
    (A : Finset T) (U C : T → Finset I) (w : T → ℝ)
    (hC : ∀ t ∈ A, C t ⊆ U t ∧ 3 ≤ (C t).card)
    (p : Coeff I) (h : ℕ) (hp : Degree p (h+3)) :
    Degree (remainder A U C w p) h := by sorry

theorem remainder_code {I G T : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (chi : G → ℝ)
    (A : Finset T) (U C : T → Finset I) (w : T → ℝ)
    (hC : ∀ t ∈ A, C t ⊆ U t ∧ (∑ i ∈ C t,f i) = 0)
    (p : Coeff I) (h : ℕ) (hp : Degree p h)
    (hw : ∀ S : Finset I, S.card ≤ h →
      (∑ t ∈ A, if U t ⊆ S then w t else 0) =
        if Primitive f S then 0 else 1) :
    codeEval f chi (remainder A U C w p) =
      codeEval f chi p - codeEval f chi (project f p) := by sorry

theorem degree_add {I : Type*} (p q : Coeff I) (h : ℕ)
    (hp : Degree p h) (hq : Degree q h) : Degree (p+q) h := by sorry

theorem degree_mono {I : Type*} (p : Coeff I) (h k : ℕ)
    (hh : h ≤ k) (hp : Degree p h) : Degree p k := by sorry

theorem primitive_add {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p q : Coeff I)
    (hp : PrimitiveCoeffs f p) (hq : PrimitiveCoeffs f q) :
    PrimitiveCoeffs f (p+q) := by sorry

theorem recursive_extension {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (h₂ : ∀ x : G,x+x=0)
    (hn : ∀ i,f i ≠ 0) (hi : Function.Injective f)
    (R : ℕ → Coeff I →ₗ[ℝ] Coeff I) (B : ℕ → ℝ)
    (hRdegree : ∀ n p, Degree p (n+3) → Degree (R (n+3) p) n)
    (hRcode : ∀ n p, Degree p (n+3) → ∀ chi : G → ℝ,
      codeEval f chi (R (n+3) p) = codeEval f chi p-codeEval f chi (project f p))
    (hPbound : ∀ n p M, Degree p (n+3) → Bounded p M →
      Bounded (project f p) ((1+B (n+3))*M))
    (hRbound : ∀ n p M, Degree p (n+3) → Bounded p M →
      Bounded (R (n+3) p) (B (n+3)*M)) :
    ∀ h p M, Degree p h → Bounded p M →
      Degree (extension (project f) R h p) h ∧
      PrimitiveCoeffs f (extension (project f) R h p) ∧
      (∀ chi : G → ℝ, codeEval f chi (extension (project f) R h p) = codeEval f chi p) ∧
      Bounded (extension (project f) R h p) (W B h*M) := by sorry

theorem primitive_extension_from_cluster_estimates {I G T : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup G]
    (f : I → G) (h₂ : ∀ x : G,x+x=0)
    (hn : ∀ i,f i ≠ 0) (hi : Function.Injective f)
    (A : ℕ → Finset T) (U C : T → Finset I) (w : T → ℝ) (B : ℕ → ℝ)
    (hC : ∀ n t, t ∈ A (n+3) → C t ⊆ U t ∧
      3 ≤ (C t).card ∧ (∑ i ∈ C t,f i) = 0)
    (hw : ∀ n S, S.card ≤ n+3 →
      (∑ t ∈ A (n+3), if U t ⊆ S then w t else 0) =
        if Primitive f S then 0 else 1)
    (hPbound : ∀ n p M, Degree p (n+3) → Bounded p M →
      Bounded (project f p) ((1+B (n+3))*M))
    (hRbound : ∀ n p M, Degree p (n+3) → Bounded p M →
      Bounded (remainder (A (n+3)) U C w p) (B (n+3)*M)) :
    ∀ h, ∃ E : Coeff I →ₗ[ℝ] Coeff I,
      ∀ p M, Degree p h → Bounded p M →
        Degree (E p) h ∧ PrimitiveCoeffs f (E p) ∧
        (∀ chi : G → ℝ,codeEval f chi (E p)=codeEval f chi p) ∧
        Bounded (E p) (W B h*M) := by sorry

end Nightfall.TensorCharacterV12.Wave6
