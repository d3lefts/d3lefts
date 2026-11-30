import AllOrderQuantumForm
import Selector
import Mathlib.Data.Fintype.Option

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 Nightfall.TensorCharacterV12.Selector
set_option maxHeartbeats 20000000

def querySign {I : Type*} (x : I → Bool) : Option I → ℝ
  | none => 1
  | some i => sign (x i)

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem toggle_mul {I : Type*} [DecidableEq I]
    (x : I → Bool) (S : Finset I) (i : I) :
    sign (x i) * monomial x S =
      monomial x (if i ∈ S then S.erase i else insert i S) := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hm : monomial x S = sign (x i) * monomial x (S.erase i) := by
      unfold monomial
      exact (Finset.mul_prod_erase S (fun j => sign (x j)) hi).symm
    rw [hm, ← mul_assoc, sign_sq, one_mul]
  · rw [if_neg hi]
    simp [monomial, Finset.prod_insert hi]

-- Multilinear reduction of an arbitrary path word, including the constant sector.
private theorem path_support_exists {I J : Type*} [DecidableEq I] [DecidableEq J]
    (b : J → Option I) (A : Finset J) :
    ∃ S : Finset I, S.card ≤ A.card ∧
      ∀ x : I → Bool, (∏ j ∈ A, querySign x (b j)) = monomial x S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by intro x; simp [monomial]⟩
  | @insert j A hj ih =>
    obtain ⟨S,hS,hprod⟩ := ih
    cases hb : b j with
    | none =>
      refine ⟨S, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj]; omega
      · intro x
        rw [Finset.prod_insert hj,hprod x,hb]
        simp [querySign]
    | some i =>
      let W := if i ∈ S then S.erase i else insert i S
      refine ⟨W, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj]
        unfold W
        split_ifs with hi
        · have hc := Finset.card_le_card (Finset.erase_subset i S)
          omega
        · rw [Finset.card_insert_of_notMem hi]
          omega
      · intro x
        rw [Finset.prod_insert hj,hprod x,hb]
        exact toggle_mul x S i

-- The physical theorem applies to any finite set of actual original rows.
-- Option.none is the known constant sector, not a paid coordinate.
theorem quantum_acceptance_degree {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E) (ψ : E)
    (effect : E →ₗ[ℂ] E) (T : ℕ)
    (hP : ∀ x a b, a ≠ b → inner ℂ (P a x) (P b x) = 0)
    (hsum : ∀ x, ∑ a, P a x = x)
    (hU : ∀ k x, ‖U k x‖ ≤ ‖x‖)
    (hψ : ‖ψ‖ ≤ 1) (hE : ∀ x, ‖effect x‖ ≤ ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (effect x)).re) :
    ∃ g : Coeff I, Degree g (T+T) ∧
      (∀ x : I → Bool, ambientEval x g =
        (inner ℂ (run P U ψ T (fun _ => querySign x))
          (effect (run P U ψ T (fun _ => querySign x)))).re) ∧
      (∀ x : I → Bool, 0 ≤ ambientEval x g ∧ ambientEval x g ≤ 1) := by
  classical
  let B := Fin (T+T) → Option I
  let S : B → Finset I := fun b =>
    Classical.choose (path_support_exists b (univ : Finset (Fin (T+T))))
  have hS (b : B) : (S b).card ≤ T+T ∧
      ∀ x : I → Bool, (∏ j, querySign x (b j)) = monomial x (S b) := by
    simpa [S] using Classical.choose_spec
      (path_support_exists b (univ : Finset (Fin (T+T))))
  let c := amplitudeCoeff P U ψ effect T
  let g : Coeff I := fun W => ∑ b : B, if S b = W then c b else 0
  have hd : Degree g (T+T) := by
    intro W hW
    unfold g
    apply Finset.sum_eq_zero
    intro b _
    have hn : S b ≠ W := by
      intro he
      have hh := (hS b).1
      rw [he] at hh
      omega
    simp [hn]
  have heval (x : I → Bool) :
      ambientEval x g = cubeForm c (fun _ => querySign x) := by
    change (∑ W : Finset I, (∑ b : B, if S b = W then c b else 0) *
      monomial x W) = ∑ b : B, c b * ∏ j, querySign x (b j)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (S b)]
    · simp [(hS b).2 x]
    · intro W _ hW
      simp [Ne.symm hW]
    · simp
  have haccept (x : I → Bool) :
      ambientEval x g =
        (inner ℂ (run P U ψ T (fun _ => querySign x))
          (effect (run P U ψ T (fun _ => querySign x)))).re := by
    rw [heval]
    exact amplitude_cube_identity P U ψ effect T (fun _ => querySign x)
  refine ⟨g, hd, haccept, ?_⟩
  intro x
  refine ⟨by rw [haccept]; exact hpos _, ?_⟩
  have hbound := amplitude_cube_bound P U ψ effect T hP hsum hU hψ hE
  have hb := hbound (fun _ => querySign x) (by
    intro j a
    cases a with
    | none => norm_num [querySign]
    | some i => cases hxi : x i <;> norm_num [querySign,sign,hxi])
  rw [heval]
  exact (abs_le.mp hb).2

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.quantum_acceptance_degree
