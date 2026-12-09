import GEQuadraticOperationalCorollary
import GEQuadraticUniformCorollary
import GESlowLeakLiteralWynerLeaf
import GEKeyExactRate

namespace Nightfall.GEv6.QuadraticTransfer
open Finset Classical Nightfall.GEv6.LocalMove Nightfall.GEv6.Mix Nightfall.GEv6.FullRank
open Nightfall.GEv6.ParallelOptimum
noncomputable section

theorem sign_tree_evalRead {I : Type} (r : ReadTree I Bool) (x : I → Bool) :
    evalRead (fun i (y : I → Bool) => y i) x r = evaluateSignTree x r := by
  induction r with
  | stop a => rfl
  | read i next ih => exact ih (x i)

/-- Promote a target-by-target finite-depth policy, all with the same real
budget, to the literal least integer worst-case observation cost. -/
theorem observation_minimum_from_real_budget {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] (p : X → ℝ) (W : X → I → Bool) (τ B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f : (I → Bool) → ℝ, (∀ x,0≤f x ∧ f x≤1) →
      Nightfall.ProductSpace.RowBound.HasProdDegreeLE f 2 →
      ∃ k : ℕ, ∃ r : ReadTree I Bool, Fits k r ∧
        (∑ y,p y*(f (W y)-evaluateSignTree (W y) r)^2) ≤ τ ∧ (k:ℝ) ≤ B) :
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (sliceMass W p) 2 τ k} q ∧ (q:ℝ) ≤ B := by
  have hF : ObservationCostAt (sliceMass W p) 2 τ ⌊B⌋₊ := by
    intro f hf hd
    obtain ⟨k,r,hr,hl,hk⟩ := h f hf hd
    refine ⟨r,fits_weaken_73 r ((Nat.le_floor_iff hB).2 hk) hr,?_⟩
    rw [treeLoss_eq_original_mse]
    simp_rw [sign_tree_evalRead]
    rw [Extraction.sum_sliceMass_mul W p (fun y => (f y-evaluateSignTree y r)^2)]
    exact hl
  let E : ∃ q, ObservationCostAt (sliceMass W p) 2 τ q := ⟨_,hF⟩
  let q := Nat.find E
  have hq : q ≤ ⌊B⌋₊ := Nat.find_min' E hF
  have hq' : (q:ℝ) ≤ ((⌊B⌋₊:ℕ):ℝ) := by exact_mod_cast hq
  exact ⟨q,⟨Nat.find_spec E,fun _ hk => Nat.find_min' E hk⟩,hq'.trans (Nat.floor_le hB)⟩

/-- Full operational observation cost on a binary law with a translation
symmetry code, hence on every common-code mixture. -/
theorem bounded_quadratic_invariant_observation_cost {n : ℕ}
    (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)
    (hp : ∀ y,0≤p y) (hp1 : ∑ y,p y=1) (hi : ∀ y (z : C),p (y+z.val)=p y)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (sliceMass actualBoolWord p) 2 τ k} q ∧
      (q:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(quadraticConverseScale^2*τ)) +
        8*(entropy (sliceMass (cosetSet C) p)/Real.log 2)/(quadraticConverseScale^2*τ)+2 := by
  have hcos : ∑ c, sliceMass (cosetSet C) p c = 1 := by
    have h := Extraction.sum_sliceMass_mul (cosetSet C) p (fun _ => (1:ℝ))
    simpa only [mul_one,hp1] using h
  have he := normalized_finite_entropy_nonnegative _ (slice_nonneg (cosetSet C) p hp) hcos
  have hden : 0 < quadraticConverseScale^2*τ := by
    have hc := quadratic_converse_scale_range.1
    positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log (n+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (R := ℝ) n])
  apply observation_minimum_from_real_budget p actualBoolWord τ (hB := by positivity)
  intro f hb hd
  exact bounded_quadratic_invariant_read_tree C p hp hp1 hi f hd hb τ hτ


/-- The uniform-code refinement in the same literal observation-cost model. -/
theorem bounded_quadratic_uniform_observation_cost {n : ℕ} [Nonempty (Fin n)]
    (C : Submodule (ZMod 2) (Word n)) (τ : ℝ) (hτ : 0 < τ) :
    let p := fun (_ : C) => 1/(Fintype.card C:ℝ)
    let W := fun y : C => actualBoolWord y.val
    ∃ q : ℕ, IsLeast {k | ObservationCostAt (sliceMass W p) 2 τ k} q ∧
      (q:ℝ) ≤ min (Module.finrank (ZMod 2) C : ℝ)
        ((Real.log (n+1)/Real.log 2)/(2*quadraticConverseScale^2*τ)) := by
  dsimp only
  have hc := quadratic_converse_scale_range.1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log (n+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (R := ℝ) n])
  apply observation_minimum_from_real_budget (fun (_ : C) => 1/(Fintype.card C:ℝ)) _ τ (hB := by positivity)
  intro f hb hd
  obtain ⟨k,r,hr,hRisk,hK⟩ := bounded_quadratic_uniform_read_tree C f hd hb τ hτ
  refine ⟨k,r,hr,?_,hK⟩
  rw [← Finset.mul_sum]
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using hRisk

end
end Nightfall.GEv6.QuadraticTransfer
