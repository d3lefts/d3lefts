import GETensorShadowDimension
import GESmallLocalityShadow

/-! The fair-product low-locality certificate, in the same list-marginal
feasibility model used for higher locality. -/
namespace Nightfall.GEv6.TensorAxis
open Finset
open Nightfall.ProductSpace.Mixture

theorem axis_short_matches_lists (L k : ℕ) (hk : k ≤ 2) (p q : WordAt L → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) (hm : shortMarginalsMatch L k p q) :
    axisMatches L k p q := by
  classical
  intro is hi
  cases is with
  | nil =>
    funext z
    have h (w : WordAt L) : ambientAxisReadout L [] w = z := by
      funext i
      exact (Nat.not_lt_zero i.val i.isLt).elim
    simp [finiteEntropyPush,h,hp,hq]
  | cons i tail =>
    cases tail with
    | nil =>
      let f : WordAt L → ZMod 2 := fun w => w i
      let g : ZMod 2 → (Fin [i].length → Bool) :=
        fun a _ => if a = 0 then false else true
      have he : ambientAxisReadout L [i] = g ∘ f := by
        funext w j
        fin_cases j <;> rfl
      rw [he,← finite_entropy_push_compose,← finite_entropy_push_compose]
      rw [show finiteEntropyPush f p = finiteEntropyPush f q from hm.1 (by simpa using hi) i]
    | cons j tail =>
      cases tail with
      | nil =>
        have hk2 : 2 ≤ k := by simpa using hi
        by_cases hij : i = j
        · subst j
          let f : WordAt L → ZMod 2 := fun w => w i
          let g : ZMod 2 → (Fin [i,i].length → Bool) :=
            fun a _ => if a = 0 then false else true
          have he : ambientAxisReadout L [i,i] = g ∘ f := by
            funext w t
            fin_cases t <;> rfl
          rw [he,← finite_entropy_push_compose,← finite_entropy_push_compose]
          rw [show finiteEntropyPush f p = finiteEntropyPush f q from hm.1 (by omega) i]
        · let f : WordAt L → ZMod 2 × ZMod 2 := fun w => (w i,w j)
          let g : (ZMod 2 × ZMod 2) → (Fin [i,j].length → Bool) :=
            fun ab t => if (if t.val = 0 then ab.1 else ab.2) = 0 then false else true
          have he : ambientAxisReadout L [i,j] = g ∘ f := by
            funext w t
            fin_cases t <;> rfl
          rw [he,← finite_entropy_push_compose,← finite_entropy_push_compose]
          rw [show finiteEntropyPush f p = finiteEntropyPush f q from hm.2 hk2 i j hij]
      | cons l rest =>
        simp only [List.length_cons] at hi
        omega

theorem axis_uniform_ambient_short_zero (L k : ℕ) (hk : k ≤ 2) :
    IsLeast (axisAmbientValues L k (uniformFiniteLaw (SecretAt L))) 0 := by
  classical
  let p := uniformFiniteLaw (WordAt L)
  let q := finiteEntropyPush (evaluate L) (uniformFiniteLaw (SecretAt L))
  have hP := uniform_ambient_is_product L
  obtain ⟨hp0,hp1⟩ := product_allowed_prob p hP
  have hq1 : ∑ x, q x = 1 :=
    (finite_entropy_push_total (evaluate L) (uniformFiniteLaw (SecretAt L))).trans
      (uniform_finite_law_total (SecretAt L))
  refine ⟨⟨p,hp0,hp1,axis_short_matches_lists L k hk p q hp1 hq1
    (uniform_product_matches_short_tensor_marginals L k),scalar_wyner_zero_of_product p hP⟩,?_⟩
  rintro v ⟨p,hp,hp1,_,rfl⟩
  exact scalar_wyner_nonnegative p hp hp1

theorem axis_uniform_shadow_bits_short_zero (L k : ℕ) (hk : k ≤ 2) :
    axisShadowBits L k (uniformFiniteLaw (SecretAt L)) = 0 := by
  unfold axisShadowBits
  rw [(axis_uniform_ambient_short_zero L k hk).csInf_eq,zero_div]

end Nightfall.GEv6.TensorAxis
