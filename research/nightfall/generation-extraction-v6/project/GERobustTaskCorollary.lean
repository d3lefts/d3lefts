import GERobustTaskRestriction

/-! Both conclusions of the robust known-support corollary in bits.
The tested vectors are in the task space and the law is on its actual dual. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem task_evaluation_character_zero :
    taskEvaluationCharacter (0 : V) = 1 := by
  ext f
  change (if f 0 = 0 then (1 : ℂ) else -1) = (1 : AddChar _ ℂ) f
  simp

theorem task_evaluation_character_add (v w : V) :
    taskEvaluationCharacter (v+w) = taskEvaluationCharacter v * taskEvaluationCharacter w := by
  ext f
  change (if f (v+w) = 0 then (1 : ℂ) else -1) =
    (if f v = 0 then 1 else -1) * (if f w = 0 then 1 else -1)
  rw [map_add]
  have e (a b : ZMod 2) :
      (if a+b = 0 then (1:ℂ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2)+1=0 := by decide
    fin_cases a <;> fin_cases b
    · change (if (0 : ZMod 2)+0 = 0 then (1:ℂ) else -1) =
        (if (0 : ZMod 2) = 0 then 1 else -1) * (if (0 : ZMod 2) = 0 then 1 else -1)
      simp
    · change (if (0 : ZMod 2)+1 = 0 then (1:ℂ) else -1) =
        (if (0 : ZMod 2) = 0 then 1 else -1) * (if (1 : ZMod 2) = 0 then 1 else -1)
      simp
    · change (if (1 : ZMod 2)+0 = 0 then (1:ℂ) else -1) =
        (if (1 : ZMod 2) = 0 then 1 else -1) * (if (0 : ZMod 2) = 0 then 1 else -1)
      simp
    · change (if (1 : ZMod 2)+1 = 0 then (1:ℂ) else -1) =
        (if (1 : ZMod 2) = 0 then 1 else -1) * (if (1 : ZMod 2) = 0 then 1 else -1)
      simp [h10,h11]
  exact e (f v) (f w)

noncomputable def taskLog2 (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem robust_task_clique_entropy [Fintype (Module.Dual (ZMod 2) V)]
    [DecidableEq (Module.Dual (ZMod 2) V)]
    (p : Module.Dual (ZMod 2) V → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (B S : Finset V) (hS : S.Nonempty)
    (hclique : ∀ s ∈ S, ∀ t ∈ S, s+t ∈ B)
    (η : ℝ) (hη : 0 ≤ η)
    (hm : ∀ v ∈ B, v ≠ 0 → |walshReal p (taskEvaluationCharacter v)| ≤ η) :
    Real.log (S.card : ℝ) - Real.log (1 + ((S.card : ℝ)-1)*η) ≤ entropy p := by
  classical
  let C := B.image taskEvaluationCharacter
  let T := S.image taskEvaluationCharacter
  have ht : T.Nonempty := by
    obtain ⟨v,hv⟩ := hS
    exact ⟨taskEvaluationCharacter v, Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  have hc : ∀ s ∈ T, ∀ t ∈ T, s*t ∈ C := by
    intro s hs t ht'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht'
    exact Finset.mem_image.mpr ⟨x+y,hclique x hx y hy,task_evaluation_character_add x y⟩
  have htest : ∀ s ∈ C, s ≠ 1 → |walshReal p s| ≤ η := by
    intro s hs hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    exact hm v hv (fun e => hn (e ▸ task_evaluation_character_zero))
  have h₂ (x : Module.Dual (ZMod 2) V) : x+x=0 := by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hcT : T.card = S.card :=
    Finset.card_image_of_injective _ task_evaluation_character_injective
  have h := robust_binary_walsh_clique_entropy h₂ p hp h1 C T ht hc η hη htest
  rwa [hcT] at h

/-- The two inequalities of the manuscript, with entropy divided by log 2
to express it in bits. The ambient probability is on the known code’s secret space. -/
theorem robust_known_support_bits [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (p : Module.Dual (ZMod 2) V → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (B : Finset V) (η : ℝ) (hη : 0 ≤ η)
    (hm : ∀ v ∈ B, v ≠ 0 → |walshReal p (taskEvaluationCharacter v)| ≤ η) :
    (∀ (S : Finset V), S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, s+t ∈ B) →
      taskLog2 (S.card : ℝ) - taskLog2 (1 + ((S.card : ℝ)-1)*η) ≤ entropy p / Real.log 2) ∧
    (∀ (J : Submodule (ZMod 2) V) [Fintype J] [Fintype (Module.Dual (ZMod 2) J)]
      [DecidableEq (Module.Dual (ZMod 2) J)],
      (∀ v : J, (v : V) ∈ B) →
      (Module.finrank (ZMod 2) J : ℝ) -
        taskLog2 (1 + ((2 : ℝ)^Module.finrank (ZMod 2) J - 1)*η^2) ≤ entropy p / Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro S hS hSS
    simp only [taskLog2, ← sub_div]
    exact div_le_div_of_nonneg_right
      (robust_task_clique_entropy p hp h1 B S hS hSS η hη hm) hlog.le
  · intro J _ _ _ hJ
    have h := robust_task_subspace_entropy J p hp h1 η hη
      (fun v hv => hm (v : V) (hJ v) (fun e => hv (Subtype.ext e)))
    unfold taskLog2
    apply (le_div_iff₀ hlog).2
    rw [sub_mul, div_mul_cancel₀ _ hlog.ne']
    exact h

end Nightfall.GEv6
