import GESlowLeakDimensionTrees
import GESlowLeakDimensionVolume

namespace Nightfall.GEv6
open Finset Classical
noncomputable section
variable {X K : Type} [Fintype X] [Fintype K]

def disagreePositions (g f : X → Bool) : Finset X :=
  univ.filter fun x => g x ≠ f x

theorem disagree_positions_injective (g : X → Bool) :
    Function.Injective (disagreePositions g) := by
  intro f f' h
  funext i
  have hm : (g i ≠ f i) ↔ (g i ≠ f' i) := by
    have he : i ∈ disagreePositions g f ↔ i ∈ disagreePositions g f' := by rw [h]
    simpa only [disagreePositions,mem_filter,mem_univ,true_and] using he
  cases hg : g i <;> cases hf : f i <;> cases hf' : f' i <;> simp_all

/-- If the union of all one-quarter balls is too small by the explicit
twelfth-power bound, a Boolean target lies outside every ball. -/
theorem hard_bool_target_of_card_bound (G : K → X → Bool)
    (h : (Fintype.card K:ℝ)^12 * (2:ℝ)^(10*Fintype.card X) <
      (2:ℝ)^(12*Fintype.card X)) :
    ∃ f : X → Bool, ∀ k, Fintype.card X < 4*(disagreePositions (G k) f).card := by
  let n := Fintype.card X
  let B := (univ : Finset X).powerset.filter fun t => 4*t.card≤n
  let close := fun k => (univ : Finset (X → Bool)).filter (fun f => 4*(disagreePositions (G k) f).card≤n)
  have hclose (k : K) : (close k).card ≤ B.card := by
    refine card_le_card_of_injOn (disagreePositions (G k)) ?_ (disagree_positions_injective _).injOn
    intro f hf
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hf).2⟩
  let U := (univ : Finset K).biUnion close
  have hcard : U.card ≤ Fintype.card K*B.card := calc
    _ ≤ ∑ k,(close k).card := card_biUnion_le
    _ ≤ ∑ _k : K,B.card := sum_le_sum fun k _ => hclose k
    _ = _ := by simp
  have hvol : (B.card:ℝ)^12 ≤ (2:ℝ)^(10*n) := by
    simpa only [n,card_univ] using
      (quarter_hamming_ball_volume_of_membership (univ : Finset X) B (by
        intro t
        simp [B,n]))
  have hUc : (U.card:ℝ) ≤ (Fintype.card K:ℝ)*(B.card:ℝ) := by exact_mod_cast hcard
  have hpow : (U.card:ℝ)^12 < (2:ℝ)^(12*n) := calc
    _ ≤ ((Fintype.card K:ℝ)*(B.card:ℝ))^12 := pow_le_pow_left₀ (by positivity) hUc _
    _ = _ := mul_pow _ _ _
    _ ≤ (Fintype.card K:ℝ)^12 * (2:ℝ)^(10*n) :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    _ < _ := h
  have huniv : (univ : Finset (X → Bool)).card = 2^n := by simp [n,Fintype.card_fun]
  have hproper : U.card < (univ : Finset (X → Bool)).card := by
    rw [huniv]
    by_contra! hn
    have hh : (2:ℝ)^n ≤ (U.card:ℝ) := by exact_mod_cast hn
    have hw := pow_le_pow_left₀ (by positivity) hh 12
    rw [← pow_mul,Nat.mul_comm n 12] at hw
    exact (not_le_of_gt hpow) hw
  have hne : ¬ (univ : Finset (X → Bool)) ⊆ U :=
    fun hg => (not_le_of_gt hproper) (card_le_card hg)
  obtain ⟨f,_,hf⟩ := not_subset.mp hne
  refine ⟨f,fun k => lt_of_not_ge (fun hk => hf ?_)⟩
  exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hk⟩⟩

end
end Nightfall.GEv6
