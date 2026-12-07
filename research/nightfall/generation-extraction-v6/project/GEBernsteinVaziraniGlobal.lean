import GEBernsteinVaziraniEstimator

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.GEv6 Nightfall.PaperVIIAffinePosterior
open Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The quotient characters are in bijection with the actual reachable
trace fiber, including adaptive repeated observations. -/
theorem bv_trace_fiber_equiv (t : Tree (ZMod 2) V) (s : Secret (ZMod 2) V) :
    ∃ e : AddChar (V ⧸ pathSpan t s) ℂ ≃
      {r : Secret (ZMod 2) V // trace t r = trace t s},
    ∀ u, binarySecretCharacter (e u).1 = post (pathSpan t s) (binarySecretCharacter s) u := by
  let L := pathSpan t s
  let E := Equiv.ofBijective binarySecretCharacter (binary_secret_character_bijective (V := V))
  let F : AddChar (V ⧸ L) ℂ → {r : Secret (ZMod 2) V // trace t r = trace t s} := fun u =>
    ⟨E.symm (post L (binarySecretCharacter s) u), (actual_trace_character_iff t s _).2
      ⟨u,(E.apply_symm_apply _).symm⟩⟩
  have he (u : AddChar (V ⧸ L) ℂ) :
      binarySecretCharacter (F u).1 = post L (binarySecretCharacter s) u :=
    E.apply_symm_apply _
  have hi (u v : AddChar (V ⧸ L) ℂ) (h : F u = F v) : u = v := by
    have hh := congrArg (fun r : {r : Secret (ZMod 2) V // trace t r = trace t s} =>
      binarySecretCharacter r.1) h
    rw [he,he] at hh
    ext b
    obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective L b
    have hval := congrArg (fun χ : AddChar V ℂ => χ a) hh
    change binarySecretCharacter s a * u (Submodule.Quotient.mk a) =
      binarySecretCharacter s a * v (Submodule.Quotient.mk a) at hval
    have hn : binarySecretCharacter s a ≠ 0 := by
      rcases char_sign (fun y : V => binary_add_self_zero y) (binarySecretCharacter s) a
        with hz | hz <;> rw [hz] <;> norm_num
    exact mul_left_cancel₀ hn hval
  have hs (r : {r : Secret (ZMod 2) V // trace t r = trace t s}) : ∃ u, F u = r := by
    obtain ⟨u,hu⟩ := (actual_trace_character_iff t s r.1).1 r.2
    refine ⟨u,Subtype.ext ?_⟩
    exact E.injective ((he u).trans hu)
  exact ⟨Equiv.ofBijective F ⟨hi,hs⟩,he⟩

local instance finiteSecret43 : Finite (Secret (ZMod 2) V) :=
  Finite.of_injective (fun (s : Secret (ZMod 2) V) => fun a => s a)
    (fun s r h => LinearMap.ext fun a => congrFun h a)

/-- Averaging by actual trace fibers, rather than assigning the same
weight to each reachable transcript, gives the original uniform risk. -/
theorem actual_bv_uniform_estimator_floor
    (t : Tree (ZMod 2) V) (r m : ℕ)
    (hr : ∀ s, (trace t s).length ≤ r) (hm : r+2 ≤ m)
    (accepts : AddChar V ℂ → Bool) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * (if accepts s then 1 else 0) - 1)
    (hB : ∀ v, |c v| ≤ 1 / (2 : ℝ)^m)
    (a : List (V × ZMod 2) → ℝ) :
    letI : Fintype (Secret (ZMod 2) V) := Fintype.ofFinite _
    let M := compress walshTransition (acceptedWalshDiagonal accepts)
    (15/64:ℝ) ≤
      (∑ s : Secret (ZMod 2) V,
        (acceptance bvUniformWeight M (binarySecretCharacter s) - a (trace t s))^2) /
      (Fintype.card (Secret (ZMod 2) V) : ℝ) := by
  classical
  dsimp only
  letI : Fintype (Secret (ZMod 2) V) := Fintype.ofFinite _
  let M := compress walshTransition (acceptedWalshDiagonal accepts)
  let g (s : Secret (ZMod 2) V) :=
    (acceptance bvUniformWeight M (binarySecretCharacter s) - a (trace t s))^2
  let U : Finset (List (V × ZMod 2)) :=
    (univ : Finset (Secret (ZMod 2) V)).image (trace t)
  have hmem (s : Secret (ZMod 2) V) (_ : s ∈ univ) : trace t s ∈ U :=
    mem_image.mpr ⟨s,mem_univ _,rfl⟩
  have hleaf (l : List (V × ZMod 2)) (hl : l ∈ U) :
      (∑ s ∈ (univ.filter fun s => trace t s = l), (15/64:ℝ)) ≤
      ∑ s ∈ (univ.filter fun s => trace t s = l), g s := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hl
    let L := pathSpan t s
    letI := quotFintype L
    obtain ⟨e,he⟩ := bv_trace_fiber_equiv t s
    have h := actual_bv_bent_estimator_floor t r m hr hm accepts c hfourier hB s (a (trace t s))
    dsimp only at h
    have heq (u : AddChar (V ⧸ L) ℂ) :
        g (e u).1 = (acceptance bvUniformWeight M
          (post L (binarySecretCharacter s) u) - a (trace t s))^2 := by
      unfold g
      rw [(e u).2,he u]
    change (15/64:ℝ) ≤
      (∑ u : AddChar (V ⧸ L) ℂ,
        (acceptance bvUniformWeight M (post L (binarySecretCharacter s) u) -
          a (trace t s))^2) / (Fintype.card (V ⧸ L) : ℝ) at h
    simp_rw [← heq] at h
    rw [Equiv.sum_comp e (fun x => g x.1)] at h
    have hcard := Fintype.card_congr e
    have hv := card_addChar_quot L
    have hcount : ((univ.filter fun r : Secret (ZMod 2) V => trace t r = trace t s).card : ℝ) =
        (Fintype.card (V ⧸ L) : ℝ) := by
      rw [← Fintype.card_subtype,← hcard]
      change (Fintype.card (AddChar (V ⧸ L) ℂ) : ℝ) = (Fintype.card (V ⧸ L) : ℝ)
      calc
        _ = ∑ _ : AddChar (V ⧸ L) ℂ, (1 : ℝ) := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
        _ = _ := hv
    have hsum : (∑ r ∈ (univ.filter fun r : Secret (ZMod 2) V => trace t r = trace t s),g r) =
        ∑ r : {r : Secret (ZMod 2) V // trace t r = trace t s},g r := by
      exact Finset.sum_subtype _ (fun x => by simp) g
    rw [Finset.sum_const,nsmul_eq_mul,hcount,hsum,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h
  have hmain := Finset.sum_le_sum (fun l hl => hleaf l hl)
  rw [Finset.sum_fiberwise_of_maps_to hmem (fun _ => (15/64:ℝ)),
    Finset.sum_fiberwise_of_maps_to hmem g] at hmain
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hmain
  exact (le_div_iff₀ (by positivity)).2 hmain

end
end Nightfall.GEv6.OneQuery
