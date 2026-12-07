import GEMixTheorem
import GERisk

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def evaluateSignTree (x : ι → Bool) : ReadTree ι Bool → ℝ
  | .stop a => a
  | .read i next => evaluateSignTree x (next (x i))

/-- Substitute two physical reads for each decoded-sign query; the stage-one
transcript is already known and only enters the branch decision. -/
def compileDecodedTree (ℓ : ι → V) (S : Finset ι) (x : ι → Bool) :
    ReadTree ι Bool → ReadTree ι Bool
  | .stop a => .stop a
  | .read i next =>
    .read i fun b => .read (repOf ℓ S i) fun c =>
      compileDecodedTree ℓ S x (next (decide (zr b * zr c * kap ℓ S x i = 1)))

theorem compile_decoded_fits (ℓ : ι → V) (S : Finset ι) (x : ι → Bool)
    (r : ReadTree ι Bool) : ∀ k, Fits k r → Fits (2*k) (compileDecodedTree ℓ S x r) := by
  induction r with
  | stop a => intro k _; cases k <;> trivial
  | read i next ih =>
    intro k hk
    cases k with
    | zero => exact False.elim hk
    | succ k =>
      rw [show 2 * (k+1) = (2*k+1)+1 by omega]
      change ∀ b c : Bool, Fits (2*k)
        (compileDecodedTree ℓ S x
          (next (decide (zr b * zr c * kap ℓ S x i = 1))))
      exact fun b c => ih _ k (hk _)

theorem decoded_branch_actual (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ)
    (hσ : ∀ a, σ a * σ a = 1) (s : AddChar V ℂ) (i : ι) :
    decide (zr (decide (coord ℓ σ s i = 1)) *
      zr (decide (coord ℓ σ s (repOf ℓ S i) = 1)) * kap ℓ S (Xread ℓ S σ s) i = 1) =
      Zdec ℓ S σ i := by
  rw [zr_decide (coord_pm ℓ σ hσ s i),
    zr_decide (coord_pm ℓ σ hσ s (repOf ℓ S i)),
    kap_Xread ℓ S σ hσ s i, ← decode_from_reads ℓ S σ hσ s i]
  cases h : Zdec ℓ S σ i <;> norm_num [zr,h]

theorem compile_decoded_evaluates (ℓ : ι → V)
    (S : Finset ι) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (s : AddChar V ℂ) (r : ReadTree ι Bool) :
    evaluateSignTree (fun i => decide (coord ℓ σ s i = 1))
      (compileDecodedTree ℓ S (Xread ℓ S σ s) r) =
    evaluateSignTree (Zdec ℓ S σ) r := by
  induction r with
  | stop a => rfl
  | read i next ih =>
    simp only [compileDecodedTree,evaluateSignTree,decoded_branch_actual ℓ S σ hσ s i]
    exact ih _

/-- Read stage one before choosing the decoded tree, so that no unpaid
dependence on the secret is introduced by choosing the latter tree. -/
def collectStageOne (next : (ι → Bool) → ReadTree ι Bool) :
    List ι → (ι → Bool) → ReadTree ι Bool
  | [], acc => next acc
  | i :: is, acc => .read i fun b => collectStageOne next is (Function.update acc i b)

theorem collect_stage_one_fits (next : (ι → Bool) → ReadTree ι Bool) (d : ℕ)
    (hnext : ∀ acc, Fits d (next acc)) (is : List ι) :
    ∀ acc, Fits (is.length + d) (collectStageOne next is acc) := by
  induction is with
  | nil => intro acc; simpa [collectStageOne] using hnext acc
  | cons i is ih =>
    intro acc
    rw [List.length_cons, show is.length + 1 + d = (is.length + d) + 1 by omega]
    change ∀ b : Bool, Fits (is.length + d) (collectStageOne next is (Function.update acc i b))
    exact fun b => ih _

theorem collect_stage_one_evaluates (x : ι → Bool)
    (next : (ι → Bool) → ReadTree ι Bool) (is : List ι) :
    ∀ acc, evaluateSignTree x (collectStageOne next is acc) =
      evaluateSignTree x (next (fun i => if i ∈ is then x i else acc i)) := by
  induction is with
  | nil => intro acc; simp [collectStageOne]
  | cons i is ih =>
    intro acc
    simp only [collectStageOne, evaluateSignTree]
    rw [ih]
    apply congrArg (fun y => evaluateSignTree x (next y))
    funext j
    by_cases h : j ∈ is
    · simp [h]
    · by_cases hji : j = i
      · subst j
        simp [h]
      · simp [h, hji, Function.update_of_ne]

theorem composed_decoded_tree (ℓ : ι → V) (S : Finset ι) (q : ℕ)
    (t : (ι → Bool) → ReadTree ι Bool) (ht : ∀ x, Fits q (t x))
    (is : List ι) (his : ∀ i, i ∈ is ↔ i ∈ S) (hcard : is.length = S.card) :
    ∃ r : ReadTree ι Bool, Fits (S.card + 2*q) r ∧
      ∀ (σ : ι → ℝ), (∀ a, σ a * σ a = 1) → ∀ s : AddChar V ℂ,
        evaluateSignTree (fun i => decide (coord ℓ σ s i = 1)) r =
          evaluateSignTree (Zdec ℓ S σ) (t (Xread ℓ S σ s)) := by
  let next := fun x => compileDecodedTree ℓ S x (t x)
  refine ⟨collectStageOne next is (fun _ => false), ?_, ?_⟩
  · rw [← hcard]
    exact collect_stage_one_fits next (2*q) (fun x => compile_decoded_fits ℓ S x (t x) q (ht x))
      is (fun _ => false)
  · intro σ hσ s
    rw [collect_stage_one_evaluates]
    simp_rw [his]
    exact compile_decoded_evaluates ℓ S σ hσ s (t (Xread ℓ S σ s))

end
end Nightfall.GEv6.Mix
