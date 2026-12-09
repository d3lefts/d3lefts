import GEInvariantSimulatorPaid
import GEMixDecodedReadTree

namespace Nightfall.GEv6.Mix
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove
open Nightfall.GEv6.OneQuery Nightfall.GEv6.CharacterMarginals
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The greedy posterior estimator as a literal decision tree on decoded bits. -/
def greedyEstimatorTree (out : (I → Bool) → ℝ) :
    ℕ → ((I → Bool) → ℝ) → ReadTree I Bool
  | 0, p => .stop (out (maj p))
  | k+1, p => .read (greedyCoord ev p) fun b =>
    greedyEstimatorTree out k (restrictB ev p (greedyCoord ev p) b)

theorem greedy_estimator_tree_fits (out : (I → Bool) → ℝ) (k : ℕ) :
    ∀ p, Fits k (greedyEstimatorTree out k p) := by
  induction k with
  | zero => intro p; trivial
  | succ k ih => intro p b; exact ih _

theorem greedy_estimator_tree_eval (out : (I → Bool) → ℝ) (z : I → Bool) (k : ℕ) :
    ∀ p, evaluateSignTree z (greedyEstimatorTree out k p) = out (pathMaj k p z) := by
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; exact ih _

variable {n : ℕ} [Nonempty (Fin n)]

theorem actual_bool_signed (y : Word n) (i : Fin n) :
    zr (actualBoolWord y i) = actualTranslation y i := by
  by_cases h : y i = 0 <;> simp [zr,actualBoolWord,actualTranslation,sgn,h]

theorem actual_decode_branch (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (y : Word n) (i : Fin n) :
    let l := WeylRank.ell C
    decide (zr (actualBoolWord y i) * zr (actualBoolWord y (repOf l S i)) *
      kap l S (actualStage1 S y) i = 1) = actualDecoded C S y i := by
  dsimp only
  have hk : kap (WeylRank.ell C) S (actualStage1 S y) i =
      ∏ j ∈ decSet (WeylRank.ell C) S i, actualTranslation y j := by
    unfold kap
    apply Finset.prod_congr rfl
    intro j hj
    rw [show actualStage1 S y j = actualBoolWord y j from
      if_pos ((decSet_spec (WeylRank.ell C) S i).1 hj), actual_bool_signed]
  simp only [actual_bool_signed,hk,actualDecoded]

theorem actual_compiled_tree_eval (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (y : Word n) (r : ReadTree (Fin n) Bool) :
    evaluateSignTree (actualBoolWord y)
      (compileDecodedTree (WeylRank.ell C) S (actualStage1 S y) r) =
      evaluateSignTree (actualDecoded C S y) r := by
  induction r with
  | stop a => rfl
  | read i next ih =>
    simp only [compileDecodedTree,evaluateSignTree, actual_decode_branch C S y i]
    exact ih _

theorem actual_source_estimate_tree (C : Submodule (ZMod 2) (Word n))
    (S : Finset (Fin n)) (pw : Fin n → ℝ) (K : Fin n → Fin n → ℂ)
    (p : Word n → ℝ) (k : ℕ) :
    ∃ r : ReadTree (Fin n) Bool, Fits (S.card+2*k) r ∧
      ∀ y, evaluateSignTree (actualBoolWord y) r = actualSourceEstimate C S pw K p k y := by
  let l := WeylRank.ell C
  let t := fun x => greedyEstimatorTree
    (fun z => blockG (clsOf l S) (gram pw K) (fun a => zr (z a) * kap l S x a))
    k (nuX l S p actualTranslation x)
  let next := fun x => compileDecodedTree l S x (t x)
  refine ⟨collectStageOne next S.toList (fun _ => false),?_,?_⟩
  · simpa only [Finset.length_toList] using collect_stage_one_fits next (2*k)
      (fun x => compile_decoded_fits l S x (t x) k (greedy_estimator_tree_fits _ k _))
      S.toList (fun _ => false)
  · intro y
    rw [collect_stage_one_evaluates]
    simp only [Finset.mem_toList]
    change evaluateSignTree (actualBoolWord y) (next (actualStage1 S y)) = _
    unfold next
    rw [actual_compiled_tree_eval,greedy_estimator_tree_eval]
    rfl

omit [Nonempty (Fin n)] in
/-- Reduce a read at the free identity phase without paying a coordinate. -/
def eraseIdentityRead : ReadTree (Fin (n+1)) Bool → ReadTree (Fin n) Bool
  | .stop a => .stop a
  | .read i next =>
    Fin.cases (eraseIdentityRead (next true))
      (fun j => .read j fun b => eraseIdentityRead (next b)) i

theorem fits_succ {I A : Type} (r : ReadTree I A) (k : ℕ)
    (h : Fits k r) : Fits (k+1) r := by
  induction r generalizing k with
  | stop a => cases k <;> trivial
  | read i next ih =>
    cases k with
    | zero => exact False.elim h
    | succ k => exact fun b => ih b k (h b)

omit [Nonempty (Fin n)] in
theorem erase_identity_fits (r : ReadTree (Fin (n+1)) Bool) (k : ℕ)
    (h : Fits k r) : Fits k (eraseIdentityRead r) := by
  induction r generalizing k with
  | stop a => cases k <;> trivial
  | read i next ih =>
    cases k with
    | zero => exact False.elim h
    | succ k =>
      revert h
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        exact fits_succ _ k (ih true k (h true))
      · intro h b
        exact ih b k (h b)

omit [Nonempty (Fin n)] in
theorem erase_identity_eval (r : ReadTree (Fin (n+1)) Bool) (y : Word n) :
    evaluateSignTree (actualBoolWord y) (eraseIdentityRead r) =
      evaluateSignTree (actualBoolWord (includeIdentity y)) r := by
  induction r with
  | stop a => rfl
  | read i next ih =>
    revert ih
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ih
      exact ih true
    · intro ih
      exact ih (actualBoolWord y j)

end
end Nightfall.GEv6.Mix
