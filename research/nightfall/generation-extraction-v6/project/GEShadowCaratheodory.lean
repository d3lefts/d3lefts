import GEShadowSaturation
import GEOneQueryCorollaries

/-! Sparse zero-moment matching by the ordinary affine Carathéodory
theorem, with no ceiling in the entropy bound (§11.1). -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod 2) G]

theorem shadow_caratheodory_entropy (h₂ : ∀ x : G, x + x = 0)
    (B : Finset (AddChar G ℂ)) (hB : (1 : AddChar G ℂ) ∈ B) :
    ∃ q : G → ℝ, (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      (∀ s ∈ B, s ≠ 1 → walshReal q s = 0) ∧
      (Finset.univ.filter (fun x => 0 < q x)).card ≤ B.card ∧
      entropy q ≤ Real.log (B.card : ℝ) := by
  classical
  let Q : Finset (AddChar G ℂ) := B.erase 1
  let P : G → (↑Q → ℝ) := fun x s => sign s.val x
  have hM : 0 < (Fintype.card G : ℝ) := by positivity
  let u : G → ℝ := fun _ => 1 / (Fintype.card G : ℝ)
  have hu0 (x : G) : 0 ≤ u x := by dsimp [u]; positivity
  have hu1 : ∑ x, u x = 1 := by
    dsimp [u]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hM.ne']
  have hmean : (∑ x, u x • P x) = 0 := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, u, P]
    rw [← Finset.mul_sum, shadow_nontrivial_sign_sum_zero h₂ s.val (Finset.mem_erase.mp s.prop).1,
      mul_zero]
  have hconv : (0 : ↑Q → ℝ) ∈ convexHull ℝ (Set.range P) := by
    rw [← hmean]
    exact (convex_convexHull ℝ (Set.range P)).sum_mem
      (fun x _ => hu0 x) hu1 (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
  obtain ⟨ι, fi, z, w, hz, ha, hw, hw1, hzw⟩ := eq_pos_convex_span_of_mem_convexHull hconv
  letI : Fintype ι := fi
  have hdim : Module.finrank ℝ (↑Q → ℝ) + 1 = B.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    change (B.erase (1 : AddChar G ℂ)).card + 1 = B.card
    rw [Finset.card_erase_of_mem hB]
    have h := Finset.card_pos.mpr ⟨1, hB⟩
    omega
  have hcount : Fintype.card ι ≤ B.card := by
    have hl : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (↑Q → ℝ) :=
      Submodule.finrank_le _
    rw [← hdim]
    exact ha.card_le_finrank_succ.trans (Nat.add_le_add_right hl 1)
  let f (i : ι) : G := Classical.choose (hz ⟨i, rfl⟩)
  have hf (i : ι) : P (f i) = z i := Classical.choose_spec (hz ⟨i, rfl⟩)
  let q := finiteEntropyPush f w
  have hq0 := finite_entropy_push_nonnegative f w (fun i => (hw i).le)
  have hq1 : ∑ x, q x = 1 := (finite_entropy_push_total f w).trans hw1
  have hqmom (s : AddChar G ℂ) (hsB : s ∈ B) (hs1 : s ≠ 1) : walshReal q s = 0 := by
    let a : ↑Q := ⟨s, Finset.mem_erase.mpr ⟨hs1, hsB⟩⟩
    have hm := congrArg (fun v : ↑Q → ℝ => v a) hzw
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hm
    calc
      walshReal q s = ∑ i, w i * sign s (f i) := walsh_of_finite_entropy_push f w s
      _ = ∑ i, w i * z i a := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun b : ℝ => w i * b) (congrFun (hf i) a)
      _ = 0 := hm
  have hsupp : (Finset.univ.filter (fun x => 0 < q x)).card ≤ B.card := by
    have hs : Finset.univ.filter (fun x => 0 < q x) ⊆ (Finset.univ : Finset ι).image f := by
      intro x hx
      by_contra hn
      have h0 : q x = 0 := by
        unfold q finiteEntropyPush
        apply Finset.sum_eq_zero
        intro i _
        exact if_neg (fun h => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
      have hp := (Finset.mem_filter.mp hx).2
      rw [h0] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    exact (Finset.card_le_card hs).trans
      ((Finset.card_image_le).trans (by simpa using hcount))
  exact ⟨q, hq0, hq1, hqmom, hsupp,
    OneQuery.entropy_le_log_card q hq0 hq1 B.card (Finset.card_pos.mpr ⟨1, hB⟩) hsupp⟩

end Nightfall.GEv6
