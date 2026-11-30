import Models
import Deletion

namespace Nightfall.TensorCharacterV12.Wave6
open Finset
set_option maxHeartbeats 10000000
theorem degree_add {I : Type*} (p q : Coeff I) (h : ℕ)
    (hp : Degree p h) (hq : Degree q h) : Degree (p+q) h := by
  intro S hs
  simp [Pi.add_apply,hp S hs,hq S hs]

theorem degree_mono {I : Type*} (p : Coeff I) (h k : ℕ)
    (hh : h ≤ k) (hp : Degree p h) : Degree p k := by
  intro S hs
  exact hp S (by omega)

theorem primitive_add {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p q : Coeff I)
    (hp : PrimitiveCoeffs f p) (hq : PrimitiveCoeffs f q) :
    PrimitiveCoeffs f (p+q) := by
  intro S hs
  simp [Pi.add_apply,hp S hs,hq S hs]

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
      Bounded (extension (project f) R h p) (W B h*M) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro p M hp hM
    by_cases hs : h ≤ 2
    · have hprim : PrimitiveCoeffs f p := by
        intro S hS
        by_cases hcard : S.card ≤ h
        · exact False.elim (hS (primitive_small f h₂ hn hi S (hcard.trans hs)))
        · exact hp S (by omega)
      have hcases : h=0 ∨ h=1 ∨ h=2 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        simpa [extension,W] using
          (show Degree p _ ∧ PrimitiveCoeffs f p ∧
            (∀ chi : G → ℝ,codeEval f chi p=codeEval f chi p) ∧ Bounded p M
            from ⟨hp,hprim,fun _ => rfl,hM⟩)
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ,h=n+3 := ⟨h-3,by omega⟩
      obtain ⟨hD,hP,hE,hB⟩ := ih n (by omega) (R (n+3) p) (B (n+3)*M)
        (hRdegree n p hp) (hRbound n p M hp hM)
      change Degree (project f p+extension (project f) R n (R (n+3) p)) (n+3) ∧
        PrimitiveCoeffs f (project f p+extension (project f) R n (R (n+3) p)) ∧
        (∀ chi : G → ℝ,codeEval f chi (project f p+extension (project f) R n (R (n+3) p))=codeEval f chi p) ∧
        Bounded (project f p+extension (project f) R n (R (n+3) p)) (W B (n+3)*M)
      refine ⟨degree_add _ _ _ (project_degree f p _ hp) (degree_mono _ _ _ (by omega) hD),
        primitive_add f _ _ (project_primitive f p) hP,?_,?_⟩
      · intro chi
        rw [map_add,hE chi,hRcode n p hp chi]
        ring
      · intro x
        rw [map_add]
        calc
          _ ≤ |ambientEval x (project f p)|+|ambientEval x (extension (project f) R n (R (n+3) p))| :=
            abs_add_le _ _
          _ ≤ (1+B (n+3))*M+W B n*(B (n+3)*M) :=
            add_le_add (hPbound n p M hp hM x) (hB x)
          _ = _ := by rw [W]; ring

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
        Bounded (E p) (W B h*M) := by
  intro h
  let R : ℕ → Coeff I →ₗ[ℝ] Coeff I := fun n => remainder (A n) U C w
  refine ⟨extension (project f) R h,?_⟩
  apply recursive_extension f h₂ hn hi R B
  · intro n p hp
    exact remainder_degree (A (n+3)) U C w
      (fun t ht => ⟨(hC n t ht).1,(hC n t ht).2.1⟩) p n hp
  · intro n p hp chi
    exact remainder_code f chi (A (n+3)) U C w
      (fun t ht => ⟨(hC n t ht).1,(hC n t ht).2.2⟩) p (n+3) hp (hw n)
  · exact hPbound
  · exact hRbound

end Nightfall.TensorCharacterV12.Wave6
